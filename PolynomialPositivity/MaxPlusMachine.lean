module

public import PolynomialPositivity.PolyMap
public import PolynomialPositivity.Lengths
public import PolynomialPositivity.Machine

/-!
# The max-plus counter machine, invariant, and simulation

This file formalizes the map of a machine, the simulation with errors, and the simulation by a
polynomial map, for a normal-form counter program `P : Prog Λ`:

* `Var Λ` and `Prog.maxPlusMap` (**the map of a machine**): the max-plus map `F` on ruler `Z`,
  counters `C 0`, `C 1`, and locations `T q` (`q : Λ`), encoding counter values `v_r` as
  `κ_r = z - c_r = 2 v_r` and locations by positions `σ_q = t_q - z`.
* `Prog.poly`, `Prog.poly_totalDegree_le`, `Prog.poly_coeff_mem`: the polynomial lift `G` of
  `P.maxPlusMap` on `Option (Var Λ)` (`none` is the unit `b`), with total degree at most `12` and
  all coefficients in `{0, 1, 2}`.
* `Prog.Invariant`, `Prog.invariant_pseudoOrbit` (**simulation with errors**): the simulation
  invariant for every pseudo-orbit with total error `0 ≤ E < 1 / 7`.
* `Prog.startNat`, `Prog.loc_eq_iff`, `Prog.Z_ne_T` (**simulation by a polynomial map**):
  instantiation with `m = max |Λ| 2`, base `B = m^20`, and `E = 1 / 10`.
-/

@[expose] public section

namespace PolynomialPositivity

open MaxPlus

/-- The coordinates of the max-plus map of a counter program with locations `Λ`:
ruler `Z` (length `z`), counters `C r` (length `c_r`), and locations `T q` (length `t_q`). -/
inductive Var (Λ : Type) where
  /-- ruler coordinate `Z` -/
  | Z
  /-- counter coordinate `C r`, storing `κ_r = z - c_r = 2 v_r` -/
  | C (r : Fin 2)
  /-- location coordinate `T q`, with position `σ_q = t_q - z` -/
  | T (q : Λ)
  deriving DecidableEq, Fintype

namespace PInstr

variable {Λ : Type}

/-- Whether the instruction holds the ruler `Z` back (adds `0` instead of `2`): true for `sub`. -/
def holdsZ : PInstr Λ → Bool
  | .sub _ _ => true
  | _ => false

/-- Whether the instruction holds counter `C r` back (adds `0` instead of `2`): true for `add r`
and for `sub r'` with `r' ≠ r`. -/
def holdsC (r : Fin 2) : PInstr Λ → Bool
  | .add r' _ => decide (r' = r)
  | .sub r' _ => decide (r' ≠ r)
  | _ => false

end PInstr

/-! ## Helpers for triples and `Finset.filterMap` -/

private theorem eval_triple {σ : Type} (d : ℕ) (u v w : σ) (x : σ → WithBot ℝ) :
    (⟨d, [u, v, w]⟩ : Term σ).eval x = ((d : ℝ) : WithBot ℝ) + (x u + (x v + x w)) := by
  simp [Term.eval]

private theorem finset_sup_eq_of_max {α : Type} {s : Finset α} {f : α → WithBot ℝ} {a : α}
    (ha : a ∈ s) (hmax : ∀ b ∈ s, f b ≤ f a) : s.sup f = f a :=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup ha)

private theorem card_filterMap_le {α β : Type} (s : Finset α) (f : α → Option β)
    (hf : ∀ a₁ a₂ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) :
    (s.filterMap f hf).card ≤ s.card := by
  change (s.1.filterMap f).card ≤ s.1.card
  induction s.1 using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    cases hfa : f a with
    | none => simp [Multiset.filterMap_cons_none _ _ hfa]; omega
    | some b => simp [Multiset.filterMap_cons_some _ _ _ hfa]; omega

theorem sum_filterMap {α β R : Type} [AddCommMonoid R] (s : Finset α) (f : α → Option β)
    (hf : ∀ a₁ a₂ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) (g : β → R) :
    ∑ b ∈ s.filterMap f hf, g b = ∑ a ∈ s, match f a with | none => 0 | some b => g b := by
  change ((s.1.filterMap f).map g).sum =
      (s.1.map fun a => match f a with | none => 0 | some b => g b).sum
  induction s.1 using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    cases hfa : f a with
    | none => simp [Multiset.filterMap_cons_none _ _ hfa, hfa, ih]
    | some b => simp [Multiset.filterMap_cons_some _ _ _ hfa, hfa, ih]

namespace Prog

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-! ## The max-plus map of a program -/

/-- The pacing constant `d ∈ {0, 2}`: `0` when the coordinate is held back, `2` otherwise. -/
def paceConst (hold : Bool) : ℕ :=
  if hold then 0 else 2

/-- The constant `d_q ∈ {0, 2}` that location `q` adds to the ruler `Z`: `0` on `sub`, `2`
otherwise. -/
def constZ (ins : PInstr Λ) : ℕ :=
  paceConst ins.holdsZ

/-- The constant in `{0, 2}` that location `q` adds to counter `C r`: `0` on `add r` or `sub r'`
with `r' ≠ r`, `2` otherwise. -/
def constC (r : Fin 2) (ins : PInstr Λ) : ℕ :=
  paceConst (ins.holdsC r)

/-- Term contributed by location `q` to `Z`: `z + d_q + 2 t_q`. -/
def termZ (P : Prog Λ) (q : Λ) : Term (Var Λ) :=
  ⟨constZ (P.instr q), [.Z, .T q, .T q]⟩

/-- Term contributed by location `q` to `C r`: `c_r + d_{q, r} + 2 t_q`. -/
def termC (P : Prog Λ) (r : Fin 2) (q : Λ) : Term (Var Λ) :=
  ⟨constC r (P.instr q), [.C r, .T q, .T q]⟩

/-- Term contributed by location `q` to `T p`, if `p` is a target of `q`:
`z + 3 + 2 t_q` for `add`, `sub`, `nop`; `c_r + 3 + 2 t_q` for the zero branch of `test`;
`z + 2 + 2 t_q` for the positive branch of `test`. -/
def incomingTerm (P : Prog Λ) (p q : Λ) : Option (Term (Var Λ)) :=
  match P.instr q with
  | .add _ next | .sub _ next | .nop next => if next = p then some ⟨3, [.Z, .T q, .T q]⟩ else none
  | .test r q0 q1 =>
      if q0 = p then some ⟨3, [.C r, .T q, .T q]⟩
      else if q1 = p then some ⟨2, [.Z, .T q, .T q]⟩
      else none

omit [Fintype Λ] [DecidableEq Λ] in
theorem termZ_inj (P : Prog Λ) : Function.Injective P.termZ := by
  intro q₁ q₂ h
  have h1 := congrArg Term.vars h
  simp only [termZ, List.cons.injEq, Var.T.injEq] at h1
  exact h1.2.1

omit [Fintype Λ] [DecidableEq Λ] in
theorem termC_inj (P : Prog Λ) (r : Fin 2) : Function.Injective (P.termC r) := by
  intro q₁ q₂ h
  have h1 := congrArg Term.vars h
  simp only [termC, List.cons.injEq, Var.T.injEq] at h1
  exact h1.2.1

omit [Fintype Λ] in
theorem incomingTerm_tag (P : Prog Λ) (p q : Λ) {t : Term (Var Λ)}
    (h : P.incomingTerm p q = some t) : t.vars[1]? = some (.T q) := by
  cases hI : P.instr q with
  | add _ _ | sub _ _ | nop _ =>
    simp only [incomingTerm, hI] at h
    split_ifs at h; obtain rfl := Option.some.inj h; rfl
  | test _ _ _ =>
    simp only [incomingTerm, hI] at h
    split_ifs at h <;> (obtain rfl := Option.some.inj h; rfl)

omit [Fintype Λ] in
theorem incomingTerm_inj (P : Prog Λ) (p : Λ) (q₁ q₂ : Λ) (t : Term (Var Λ))
    (h₁ : P.incomingTerm p q₁ = some t) (h₂ : P.incomingTerm p q₂ = some t) : q₁ = q₂ := by
  have e1 := P.incomingTerm_tag p q₁ h₁
  have e2 := P.incomingTerm_tag p q₂ h₂
  rw [e1] at e2
  exact Var.T.inj (Option.some.inj e2)

/-- The max-plus map `F` of a counter program `P`. -/
def maxPlusMap (P : Prog Λ) : Map (Var Λ) where
  terms
    | .Z => Finset.univ.image P.termZ
    | .C r => Finset.univ.image (P.termC r)
    | .T p => Finset.univ.filterMap (P.incomingTerm p) (P.incomingTerm_inj p)

theorem maxPlusMap_deg_le (P : Prog Λ) (v : Var Λ) (t : Term (Var Λ))
    (ht : t ∈ P.maxPlusMap.terms v) : t.const + t.vars.length ≤ 6 := by
  cases v with
  | Z =>
    simp only [maxPlusMap, Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨q, rfl⟩ := ht
    simp only [termZ, constZ, paceConst, List.length_cons, List.length_nil]
    split_ifs <;> omega
  | C r =>
    simp only [maxPlusMap, Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨q, rfl⟩ := ht
    simp only [termC, constC, paceConst, List.length_cons, List.length_nil]
    split_ifs <;> omega
  | T p =>
    simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and] at ht
    obtain ⟨q, hq⟩ := ht
    cases hI : P.instr q with
    | add _ _ | sub _ _ | nop _ =>
      simp only [incomingTerm, hI] at hq
      split_ifs at hq; obtain rfl := Option.some.inj hq; simp
    | test _ _ _ =>
      simp only [incomingTerm, hI] at hq
      split_ifs at hq <;> (obtain rfl := Option.some.inj hq; simp)

theorem maxPlusMap_card_le (P : Prog Λ) (v : Var Λ) :
    (P.maxPlusMap.terms v).card ≤ Fintype.card Λ := by
  cases v with
  | Z => exact Finset.card_image_le
  | C r => exact Finset.card_image_le
  | T p => exact card_filterMap_le Finset.univ (P.incomingTerm p) (P.incomingTerm_inj p)

/-! ## The lifted polynomial map `Prog.poly` (degree ≤ 12, coefficients in `{0, 1, 2}`) -/

/-- The lifted integer polynomial map `G` of a counter program `P` (the lift of the map of a
machine), with the unit `b` at coordinate `none`. -/
noncomputable def poly (P : Prog Λ) (w : Option (Var Λ)) : MvPolynomial (Option (Var Λ)) ℤ :=
  P.maxPlusMap.poly w

theorem eval_poly (P : Prog Λ) (x : Option (Var Λ) → ℤ) (w : Option (Var Λ)) :
    MvPolynomial.eval x (P.poly w) = P.maxPlusMap.lift x w :=
  P.maxPlusMap.eval_poly x w

theorem polyOrbit_poly_natCast (P : Prog Λ) (x : Option (Var Λ) → ℕ) (n : ℕ)
    (w : Option (Var Λ)) :
    polyOrbit P.poly (fun u => (x u : ℤ)) n w =
      (((P.maxPlusMap.lift)^[n] x w : ℕ) : ℤ) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have h : polyOrbit P.poly (fun u => (x u : ℤ)) n =
        fun u => (((P.maxPlusMap.lift)^[n] x u : ℕ) : ℤ) := funext ih
    rw [polyOrbit_succ, eval_poly, h, Function.iterate_succ_apply']
    exact (P.maxPlusMap.map_lift (Nat.castRingHom ℤ) _ w).symm

/-- Every coordinate of `P.poly` has total degree at most `12`. -/
theorem poly_totalDegree_le (P : Prog Λ) (w : Option (Var Λ)) :
    (P.poly w).totalDegree ≤ 12 :=
  P.maxPlusMap.poly_totalDegree_le (d := 6) (by omega) P.maxPlusMap_deg_le w

/-- Every coefficient of every coordinate of `P.poly` lies in `{0, 1, 2}`. -/
theorem poly_coeff_mem (P : Prog Λ) (w : Option (Var Λ)) (d : Option (Var Λ) →₀ ℕ) :
    (P.poly w).coeff d ∈ ({0, 1, 2} : Set ℤ) := by
  have hT_monom : ∀ (k : ℕ) (v : Var Λ) (_ : ∀ q, v ≠ .T q) (q p : Λ),
      (⟨k, [v, .T q, .T q]⟩ : Term (Var Λ)).monom (some (.T p)) = if p = q then 2 else 0 := by
    intro k v hv q p
    simp only [Term.monom, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finsupp.coe_add, Pi.add_apply]
    have h0 : Finsupp.single (none : Option (Var Λ)) k (some (.T p)) = 0 :=
      Finsupp.single_eq_of_ne (by simp)
    have h1 : Finsupp.single (some v) 1 (some (.T p)) = 0 :=
      Finsupp.single_eq_of_ne fun h => hv p (Option.some.inj h).symm
    rw [h0, h1, zero_add, zero_add]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right hpq]
      simp [Finsupp.single_eq_of_ne (fun h => hpq (Var.T.inj (Option.some.inj h)))]
  cases w with
  | none =>
    have h : P.poly none = MvPolynomial.monomial (Finsupp.single none 2) 1 := by
      simp [poly, Map.poly, Map.lift, Map.liftStep, MvPolynomial.X_pow_eq_monomial]
    rw [h, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  | some v =>
    change (P.maxPlusMap.liftStep
        (fun u => (MvPolynomial.X u : MvPolynomial _ ℤ)) (some v) ^ 2).coeff d ∈ _
    cases v with
    | Z =>
      have hL : P.maxPlusMap.liftStep (fun u => (MvPolynomial.X u : MvPolynomial _ ℤ)) (some .Z) =
          ∑ q ∈ Finset.univ, MvPolynomial.monomial (P.termZ q).monom 1 := by
        simp only [Map.liftStep, maxPlusMap]
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => P.termZ_inj h)]
        exact Finset.sum_congr rfl fun q _ => (P.termZ q).evalLift_eq_monomial
      rw [hL]
      exact sq_sum_monomial_coeff_mem (fun p => some (.T p)) Finset.univ
        (fun q => (P.termZ q).monom) (fun q _ p => hT_monom _ .Z (by simp) q p) d
    | C r =>
      have hL : P.maxPlusMap.liftStep (fun u => (MvPolynomial.X u : MvPolynomial _ ℤ))
            (some (.C r)) =
          ∑ q ∈ Finset.univ, MvPolynomial.monomial (P.termC r q).monom 1 := by
        simp only [Map.liftStep, maxPlusMap]
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => P.termC_inj r h)]
        exact Finset.sum_congr rfl fun q _ => (P.termC r q).evalLift_eq_monomial
      rw [hL]
      exact sq_sum_monomial_coeff_mem (fun p => some (.T p)) Finset.univ
        (fun q => (P.termC r q).monom) (fun q _ p => hT_monom _ (.C r) (by simp) q p) d
    | T p =>
      let S : Finset Λ := Finset.univ.filter fun q => (P.incomingTerm p q).isSome
      let e : Λ → Option (Var Λ) →₀ ℕ := fun q =>
        match P.incomingTerm p q with
        | none => 0
        | some t => t.monom
      have hL : P.maxPlusMap.liftStep (fun u => (MvPolynomial.X u : MvPolynomial _ ℤ))
            (some (.T p)) =
          ∑ q ∈ S, MvPolynomial.monomial (e q) 1 := by
        simp only [Map.liftStep, maxPlusMap]
        rw [sum_filterMap, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases hq : P.incomingTerm p q with
        | none => simp
        | some t => simp [e, hq, t.evalLift_eq_monomial]
      rw [hL]
      refine sq_sum_monomial_coeff_mem (fun p' => some (.T p')) S e (fun q hq p' => ?_) d
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hq
      obtain ⟨t, ht⟩ := hq
      simp only [e, ht]
      cases hI : P.instr q with
      | add _ _ | sub _ _ | nop _ =>
        simp only [incomingTerm, hI] at ht
        split_ifs at ht; obtain rfl := Option.some.inj ht
        exact hT_monom 3 .Z (by simp) q p'
      | test r _ _ =>
        simp only [incomingTerm, hI] at ht
        split_ifs at ht
        · obtain rfl := Option.some.inj ht; exact hT_monom 3 (.C r) (by simp) q p'
        · obtain rfl := Option.some.inj ht; exact hT_monom 2 .Z (by simp) q p'

/-! ## Simulation with errors: the invariant (`E < 1 / 7`) -/

omit [Fintype Λ] [DecidableEq Λ] in
theorem not_isTestTarget_of_constZ_zero {P : Prog Λ} (hNF : P.NF) {q : Λ}
    (h0 : constZ (P.instr q) = 0) : ¬ P.IsTestTarget q := by
  intro ht
  obtain ⟨p, hp⟩ := hNF.nop_of_isTestTarget ht
  rw [hp] at h0
  simp [constZ, paceConst, PInstr.holdsZ] at h0

omit [Fintype Λ] [DecidableEq Λ] in
theorem not_isTestTarget_of_constC_zero {P : Prog Λ} (hNF : P.NF) {q : Λ} {r : Fin 2}
    (h0 : constC r (P.instr q) = 0) : ¬ P.IsTestTarget q := by
  intro ht
  obtain ⟨p, hp⟩ := hNF.nop_of_isTestTarget ht
  rw [hp] at h0
  simp [constC, paceConst, PInstr.holdsC] at h0

omit [Fintype Λ] [DecidableEq Λ] in
theorem two_mul_val_step (P : Prog Λ) (cfg : Config Λ)
    (hsafe : ∀ r next, P.instr cfg.loc = .sub r next → 1 ≤ cfg.val r) (r : Fin 2) :
    2 * ((P.step cfg).val r : ℝ) =
      2 * (cfg.val r : ℝ) + (constZ (P.instr cfg.loc) : ℝ) -
        (constC r (P.instr cfg.loc) : ℝ) := by
  rcases hI : P.instr cfg.loc with ⟨r', nx⟩ | ⟨r', nx⟩ | nx | ⟨r', q0, q1⟩
  · by_cases hr : r' = r
    · subst hr
      simp [Prog.step, hI, constZ, constC, paceConst, PInstr.holdsZ, PInstr.holdsC]
      ring
    · simp [Prog.step, hI, constZ, constC, paceConst, PInstr.holdsZ, PInstr.holdsC, hr,
        Function.update_of_ne (Ne.symm hr)]
  · have h1 := hsafe r' nx hI
    by_cases hr : r' = r
    · subst hr
      have hsub : ((cfg.val r' - 1 : ℕ) : ℝ) = (cfg.val r' : ℝ) - 1 := by
        simpa using (Nat.cast_sub (R := ℝ) h1)
      simp only [Prog.step, hI, Function.update_self, constZ, constC, paceConst, PInstr.holdsZ,
        PInstr.holdsC, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_zero, Nat.cast_ofNat, hsub]
      ring
    · simp [Prog.step, hI, constZ, constC, paceConst, PInstr.holdsZ, PInstr.holdsC, hr,
        Function.update_of_ne (Ne.symm hr)]
  · simp [Prog.step, hI, constZ, constC, paceConst, PInstr.holdsZ, PInstr.holdsC]
  · simp [Prog.step, hI, constZ, constC, paceConst, PInstr.holdsZ, PInstr.holdsC]

/-- The invariant of the simulation with errors for total error budget `E < 1 / 7` and running error
sum `En = ε_0 + … + ε_{n-1} ≤ E`:

1. (counters) `|κ_r - 2 v_r| ≤ En`, where `κ_r = z - c_r`;
2. (lead) the current location leads by `1 - E`, and by `2 - 3 E` unless it is a test target;
3. (readout) for every non-test-target `p`, position `σ_p = t_p - z` is at least `1 - E` if `p`
   is current, and at most `-(1 - 7 E)` otherwise. -/
structure Invariant (P : Prog Λ) (E En : ℝ) (cfg : Config Λ) (x : Var Λ → WithBot ℝ) : Prop where
  /-- Ruler `z`, counter lengths `c_r`, location lengths `t_q` satisfy items 1–3 of the
  simulation with errors. -/
  state : ∃ z : ℝ, x .Z = (z : WithBot ℝ) ∧
    (∀ r, ∃ c : ℝ, x (.C r) = (c : WithBot ℝ) ∧ |(z - c) - 2 * (cfg.val r : ℝ)| ≤ En) ∧
    (∃ t : ℝ, x (.T cfg.loc) = (t : WithBot ℝ) ∧
      (∀ q, q ≠ cfg.loc → x (.T q) ≤ ((t - (1 - E) : ℝ) : WithBot ℝ)) ∧
      (¬ P.IsTestTarget cfg.loc →
        ∀ q, q ≠ cfg.loc → x (.T q) ≤ ((t - (2 - 3 * E) : ℝ) : WithBot ℝ)) ∧
      (¬ P.IsTestTarget cfg.loc → z + (1 - E) ≤ t)) ∧
    (∀ p, ¬ P.IsTestTarget p → p ≠ cfg.loc → x (.T p) ≤ ((z - (1 - 7 * E) : ℝ) : WithBot ℝ))

theorem Invariant.eval_mux {P : Prog Λ} {E En : ℝ} {cfg : Config Λ} {x : Var Λ → WithBot ℝ}
    (hE : E < 1 / 7) (h : P.Invariant E En cfg x) {t : ℝ} (ht : x (.T cfg.loc) = (t : WithBot ℝ))
    (hold : Λ → Bool) (hhold : paceConst (hold cfg.loc) = 0 → ¬ P.IsTestTarget cfg.loc)
    {Y : Var Λ} {y : ℝ} (hY : x Y = (y : WithBot ℝ)) :
    (Finset.univ.image fun q : Λ => (⟨paceConst (hold q), [Y, .T q, .T q]⟩ : Term (Var Λ))).sup
        (fun tm => tm.eval x) =
      (((paceConst (hold cfg.loc) : ℝ) + y + 2 * t : ℝ) : WithBot ℝ) := by
  obtain ⟨_, _, _, ⟨t₀, ht₀, hlead, hlead', _⟩, _⟩ := h.state
  have htt : t₀ = t := WithBot.coe_inj.mp (ht₀.symm.trans ht)
  rw [htt] at hlead hlead'
  set tm : Λ → Term (Var Λ) := fun q => ⟨paceConst (hold q), [Y, .T q, .T q]⟩
  have hcur : (tm cfg.loc).eval x =
      (((paceConst (hold cfg.loc) : ℝ) + y + 2 * t : ℝ) : WithBot ℝ) := by
    rw [eval_triple, hY, ht]
    simp only [← WithBot.coe_add]
    congr 1; ring
  rw [← hcur]
  refine finset_sup_eq_of_max (Finset.mem_image_of_mem tm (Finset.mem_univ cfg.loc)) ?_
  intro u hu
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
  obtain ⟨q, rfl⟩ := hu
  by_cases hq : q = cfg.loc
  · subst hq; exact le_rfl
  · rw [hcur]
    have hd_le : (paceConst (hold q) : ℝ) ≤ 2 := by
      unfold paceConst; split_ifs <;> norm_num
    have hq_le : x (.T q) + x (.T q) ≤
        (((paceConst (hold cfg.loc) : ℝ) - 2 + 2 * t : ℝ) : WithBot ℝ) := by
      cases hhc : hold cfg.loc
      · have h1 := hlead q hq
        calc x (.T q) + x (.T q)
            ≤ ((t - (1 - E) : ℝ) : WithBot ℝ) + ((t - (1 - E) : ℝ) : WithBot ℝ) :=
              add_le_add h1 h1
          _ = ((t - (1 - E) + (t - (1 - E)) : ℝ) : WithBot ℝ) := (WithBot.coe_add _ _).symm
          _ ≤ (((paceConst false : ℝ) - 2 + 2 * t : ℝ) : WithBot ℝ) := by
              rw [WithBot.coe_le_coe]; simp [paceConst]; linarith
      · have h0 : paceConst (hold cfg.loc) = 0 := by simp [paceConst, hhc]
        have h1 := hlead' (hhold h0) q hq
        calc x (.T q) + x (.T q)
            ≤ ((t - (2 - 3 * E) : ℝ) : WithBot ℝ) + ((t - (2 - 3 * E) : ℝ) : WithBot ℝ) :=
              add_le_add h1 h1
          _ = ((t - (2 - 3 * E) + (t - (2 - 3 * E)) : ℝ) : WithBot ℝ) :=
              (WithBot.coe_add _ _).symm
          _ ≤ (((paceConst true : ℝ) - 2 + 2 * t : ℝ) : WithBot ℝ) := by
              rw [WithBot.coe_le_coe]; simp [paceConst]; linarith
    rw [eval_triple, hY]
    calc ((paceConst (hold q) : ℝ) : WithBot ℝ) + ((y : WithBot ℝ) + (x (.T q) + x (.T q)))
        ≤ ((paceConst (hold q) : ℝ) : WithBot ℝ) +
            ((y : WithBot ℝ) + (((paceConst (hold cfg.loc) : ℝ) - 2 + 2 * t : ℝ) : WithBot ℝ)) :=
          add_le_add le_rfl (add_le_add le_rfl hq_le)
      _ = (((paceConst (hold q) : ℝ) + y + ((paceConst (hold cfg.loc) : ℝ) - 2 + 2 * t) : ℝ) :
            WithBot ℝ) := by
          simp only [← WithBot.coe_add]; congr 1; ring
      _ ≤ (((paceConst (hold cfg.loc) : ℝ) + y + 2 * t : ℝ) : WithBot ℝ) := by
          rw [WithBot.coe_le_coe]; linarith

theorem Invariant.eval_Z {P : Prog Λ} {E En : ℝ} {cfg : Config Λ} {x : Var Λ → WithBot ℝ}
    (hNF : P.NF) (hE : E < 1 / 7) (h : P.Invariant E En cfg x) {z t : ℝ}
    (hz : x .Z = (z : WithBot ℝ)) (ht : x (.T cfg.loc) = (t : WithBot ℝ)) :
    P.maxPlusMap.eval x .Z = (((constZ (P.instr cfg.loc) : ℝ) + z + 2 * t : ℝ) : WithBot ℝ) :=
  h.eval_mux hE ht (fun q => (P.instr q).holdsZ) (not_isTestTarget_of_constZ_zero hNF) hz

theorem Invariant.eval_C {P : Prog Λ} {E En : ℝ} {cfg : Config Λ} {x : Var Λ → WithBot ℝ}
    (hNF : P.NF) (hE : E < 1 / 7) (h : P.Invariant E En cfg x) {t : ℝ}
    (ht : x (.T cfg.loc) = (t : WithBot ℝ)) {r : Fin 2} {c : ℝ}
    (hc : x (.C r) = (c : WithBot ℝ)) :
    P.maxPlusMap.eval x (.C r) =
      (((constC r (P.instr cfg.loc) : ℝ) + c + 2 * t : ℝ) : WithBot ℝ) :=
  h.eval_mux hE ht (fun q => (P.instr q).holdsC r) (not_isTestTarget_of_constC_zero hNF) hc

omit [Fintype Λ] in
/-- Upper bound on any term contributed to `T p` by a non-current location `q ≠ cfg.loc`:
at most `w + 3 - 2 g + En`, where `w = z + 2 t_cur` and `g` is the current lead. -/
theorem Invariant.eval_incoming_le_of_ne {P : Prog Λ} {E En : ℝ} {cfg : Config Λ}
    {x : Var Λ → WithBot ℝ} (hEn : 0 ≤ En) (h : P.Invariant E En cfg x)
    {z t g : ℝ} (hz : x .Z = (z : WithBot ℝ))
    (hg : ∀ q, q ≠ cfg.loc → x (.T q) ≤ ((t - g : ℝ) : WithBot ℝ))
    {p q : Λ} (hq : q ≠ cfg.loc) {tm : Term (Var Λ)} (htm : P.incomingTerm p q = some tm) :
    tm.eval x ≤ ((3 + z + 2 * t - 2 * g + En : ℝ) : WithBot ℝ) := by
  obtain ⟨z₀, hz₀, hctr, _, _⟩ := h.state
  have hzz : z₀ = z := WithBot.coe_inj.mp (hz₀.symm.trans hz)
  rw [hzz] at hctr
  have h2q : x (.T q) + x (.T q) ≤ ((2 * t - 2 * g : ℝ) : WithBot ℝ) := by
    calc x (.T q) + x (.T q)
        ≤ ((t - g : ℝ) : WithBot ℝ) + ((t - g : ℝ) : WithBot ℝ) :=
          add_le_add (hg q hq) (hg q hq)
      _ = ((2 * t - 2 * g : ℝ) : WithBot ℝ) := by
          rw [← WithBot.coe_add]; congr 1; ring
  have hC : ∀ r, x (.C r) ≤ ((z + En : ℝ) : WithBot ℝ) := by
    intro r
    obtain ⟨c, hc, hcb⟩ := hctr r
    rw [hc, WithBot.coe_le_coe]
    have hv0 : (0 : ℝ) ≤ (cfg.val r : ℝ) := Nat.cast_nonneg _
    have hlow := (abs_le.mp hcb).1
    linarith
  cases hI : P.instr q with
  | add _ _ | sub _ _ | nop _ =>
    simp only [incomingTerm, hI] at htm
    split_ifs at htm
    obtain rfl := Option.some.inj htm
    rw [eval_triple, hz]
    calc ((3 : ℝ) : WithBot ℝ) + ((z : WithBot ℝ) + (x (.T q) + x (.T q)))
        ≤ ((3 : ℝ) : WithBot ℝ) + ((z : WithBot ℝ) + ((2 * t - 2 * g : ℝ) : WithBot ℝ)) :=
          add_le_add le_rfl (add_le_add le_rfl h2q)
      _ = ((3 + z + 2 * t - 2 * g : ℝ) : WithBot ℝ) := by
          simp only [← WithBot.coe_add]; congr 1; ring
      _ ≤ ((3 + z + 2 * t - 2 * g + En : ℝ) : WithBot ℝ) := by
          rw [WithBot.coe_le_coe]; linarith
  | test r' _ _ =>
    simp only [incomingTerm, hI] at htm
    split_ifs at htm
    · obtain rfl := Option.some.inj htm
      rw [eval_triple]
      calc ((3 : ℝ) : WithBot ℝ) + (x (.C r') + (x (.T q) + x (.T q)))
          ≤ ((3 : ℝ) : WithBot ℝ) +
              (((z + En : ℝ) : WithBot ℝ) + ((2 * t - 2 * g : ℝ) : WithBot ℝ)) :=
            add_le_add le_rfl (add_le_add (hC r') h2q)
        _ = ((3 + z + 2 * t - 2 * g + En : ℝ) : WithBot ℝ) := by
            simp only [← WithBot.coe_add]; congr 1; ring
    · obtain rfl := Option.some.inj htm
      rw [eval_triple, hz]
      calc ((2 : ℝ) : WithBot ℝ) + ((z : WithBot ℝ) + (x (.T q) + x (.T q)))
          ≤ ((2 : ℝ) : WithBot ℝ) + ((z : WithBot ℝ) + ((2 * t - 2 * g : ℝ) : WithBot ℝ)) :=
            add_le_add le_rfl (add_le_add le_rfl h2q)
        _ = ((2 + z + 2 * t - 2 * g : ℝ) : WithBot ℝ) := by
            simp only [← WithBot.coe_add]; congr 1; ring
        _ ≤ ((3 + z + 2 * t - 2 * g + En : ℝ) : WithBot ℝ) := by
            rw [WithBot.coe_le_coe]; linarith

/-- One step of the simulation with errors: any pseudo-step with `En + ε ≤ E < 1 / 7` preserves
`Invariant`. -/
theorem Invariant.step {P : Prog Λ} {E En ε : ℝ} {cfg : Config Λ} {x x' : Var Λ → WithBot ℝ}
    (hNF : P.NF) (hE : E < 1 / 7) (hEn : 0 ≤ En) (hε : 0 ≤ ε) (hsum : En + ε ≤ E)
    (hsafe : ∀ r next, P.instr cfg.loc = .sub r next → 1 ≤ cfg.val r)
    (h : P.Invariant E En cfg x) (hstep : PseudoStep P.maxPlusMap ε x x') :
    P.Invariant E (En + ε) (P.step cfg) x' := by
  obtain ⟨z, hz, hctr, ⟨t, ht, hlead, hlead', _⟩, _⟩ := h.state
  set dZ : ℝ := (constZ (P.instr cfg.loc) : ℝ)
  have hdZ_le : dZ ≤ 2 := by
    simp only [dZ, constZ, paceConst]; split_ifs <;> norm_num
  have hdZ_nonneg : 0 ≤ dZ := Nat.cast_nonneg _
  -- New ruler `z'`
  obtain ⟨z', hz', hz'_lo, hz'_hi⟩ := hstep.exists_coe (h.eval_Z hNF hE hz ht)
  -- New counters `c_r'` (error grows by at most `ε`)
  have hctr' : ∀ r, ∃ c' : ℝ, x' (.C r) = (c' : WithBot ℝ) ∧
      |(z' - c') - 2 * ((P.step cfg).val r : ℝ)| ≤ En + ε := by
    intro r
    obtain ⟨c, hc, hcb⟩ := hctr r
    obtain ⟨c', hc', hc'_lo, hc'_hi⟩ := hstep.exists_coe (h.eval_C hNF hE ht hc)
    refine ⟨c', hc', abs_le.mpr ?_⟩
    have hstep_v := two_mul_val_step P cfg hsafe r
    have ⟨hblo, hbhi⟩ := abs_le.mp hcb
    constructor <;> linarith
  -- Upper bound for any location `p` receiving no term from `cfg.loc`
  have h_other_upper : ∀ (g : ℝ)
      (_ : ∀ q, q ≠ cfg.loc → x (.T q) ≤ ((t - g : ℝ) : WithBot ℝ))
      (p : Λ), P.incomingTerm p cfg.loc = none →
      x' (.T p) ≤ ((3 + z + 2 * t - 2 * g + En + ε : ℝ) : WithBot ℝ) := by
    intro g hg p hnone
    have hsup : P.maxPlusMap.eval x (.T p) ≤ ((3 + z + 2 * t - 2 * g + En : ℝ) : WithBot ℝ) := by
      refine Finset.sup_le fun tm htm => ?_
      simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and] at htm
      obtain ⟨q, hq⟩ := htm
      have hne : q ≠ cfg.loc := by
        intro e; subst e; rw [hnone] at hq; cases hq
      exact h.eval_incoming_le_of_ne hEn hz hg hne hq
    exact hstep.le_coe hsup
  -- Non-branching instructions (`add`, `sub`, `nop`)
  have hsimple : ∀ next, (P.step cfg).loc = next →
      (∀ p, P.incomingTerm p cfg.loc =
        if next = p then some ⟨3, [.Z, .T cfg.loc, .T cfg.loc]⟩ else none) →
      P.Invariant E (En + ε) (P.step cfg) x' := by
    intro next hloc hinc
    set tm_cur : Term (Var Λ) := ⟨3, [.Z, .T cfg.loc, .T cfg.loc]⟩
    have htm_cur : tm_cur.eval x = ((3 + z + 2 * t : ℝ) : WithBot ℝ) := by
      rw [eval_triple, hz, ht]
      simp only [← WithBot.coe_add]
      congr 1; ring
    have heval_next : P.maxPlusMap.eval x (.T next) = ((3 + z + 2 * t : ℝ) : WithBot ℝ) := by
      rw [← htm_cur]
      refine finset_sup_eq_of_max ?_ ?_
      · simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and]
        exact ⟨cfg.loc, by rw [hinc next, ite_eq_left rfl]⟩
      · intro tm htm
        simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and] at htm
        obtain ⟨q, hq⟩ := htm
        by_cases hqc : q = cfg.loc
        · subst hqc
          rw [hinc next, ite_eq_left rfl] at hq
          obtain rfl := Option.some.inj hq
          exact le_rfl
        · rw [htm_cur]
          exact (h.eval_incoming_le_of_ne hEn hz hlead hqc hq).trans
            (WithBot.coe_le_coe.2 (by linarith))
    obtain ⟨t', ht', ht'_lo, _⟩ := hstep.exists_coe heval_next
    have hloser : ∀ p, p ≠ next →
        x' (.T p) ≤ ((3 + z + 2 * t - 2 * (1 - E) + En + ε : ℝ) : WithBot ℝ) :=
      fun p hp => h_other_upper (1 - E) hlead p (by rw [hinc p, ite_eq_right (Ne.symm hp)])
    refine ⟨⟨z', hz', hctr', ?_, ?_⟩⟩
    · refine ⟨t', by rw [hloc]; exact ht', fun q hq => ?_, fun _ q hq => ?_, fun _ => by linarith⟩
      · rw [hloc] at hq
        exact (hloser q hq).trans (WithBot.coe_le_coe.2 (by linarith))
      · rw [hloc] at hq
        exact (hloser q hq).trans (WithBot.coe_le_coe.2 (by linarith))
    · intro p _ hp
      rw [hloc] at hp
      cases hbz : (P.instr cfg.loc).holdsZ
      · have hdZ2 : dZ = 2 := by simp [dZ, constZ, paceConst, hbz]
        exact (hloser p hp).trans (WithBot.coe_le_coe.2 (by linarith))
      · have hdZ0 : dZ = 0 := by simp [dZ, constZ, paceConst, hbz]
        have hnt : ¬ P.IsTestTarget cfg.loc :=
          not_isTestTarget_of_constZ_zero hNF (by simp [constZ, paceConst, hbz])
        have hstrong := h_other_upper (2 - 3 * E) (hlead' hnt) p
          (by rw [hinc p, ite_eq_right (Ne.symm hp)])
        exact hstrong.trans (WithBot.coe_le_coe.2 (by linarith))
  -- Dispatch on the instruction at `cfg.loc`
  rcases hP : P.instr cfg.loc with ⟨r, next⟩ | ⟨r, next⟩ | next | ⟨r, q0, q1⟩
  · exact hsimple next (by simp [Prog.step, hP]) fun p => by simp [incomingTerm, hP]
  · exact hsimple next (by simp [Prog.step, hP]) fun p => by simp [incomingTerm, hP]
  · exact hsimple next (by simp [Prog.step, hP]) fun p => by simp [incomingTerm, hP]
  · -- Branching instruction `test r q0 q1`
    have hne : q0 ≠ q1 := (hNF cfg.loc r q0 q1 hP).1
    have hdZ2 : dZ = 2 := by simp [dZ, constZ, paceConst, PInstr.holdsZ, hP]
    have hnt : ¬ P.IsTestTarget cfg.loc := by
      intro ht'
      obtain ⟨q, hq⟩ := hNF.nop_of_isTestTarget ht'
      rw [hP] at hq
      cases hq
    have hlead_strong := hlead' hnt
    have htt0 : P.IsTestTarget q0 := ⟨cfg.loc, r, q0, q1, hP, Or.inl rfl⟩
    have htt1 : P.IsTestTarget q1 := ⟨cfg.loc, r, q0, q1, hP, Or.inr rfl⟩
    obtain ⟨c, hc, hcb⟩ := hctr r
    have hfar : ∀ p, p ≠ q0 → p ≠ q1 →
        x' (.T p) ≤ ((3 + z + 2 * t - 2 * (2 - 3 * E) + En + ε : ℝ) : WithBot ℝ) := by
      intro p h0 h1
      have hnone : P.incomingTerm p cfg.loc = none := by
        simp [incomingTerm, hP, Ne.symm h0, Ne.symm h1]
      exact h_other_upper (2 - 3 * E) hlead_strong p hnone
    have hoth_far : ∀ p, ¬ P.IsTestTarget p →
        x' (.T p) ≤ ((z' - (1 - 7 * E) : ℝ) : WithBot ℝ) := by
      intro p hp
      have h0 : p ≠ q0 := fun e => hp (e ▸ htt0)
      have h1 : p ≠ q1 := fun e => hp (e ▸ htt1)
      exact (hfar p h0 h1).trans (WithBot.coe_le_coe.2 (by linarith))
    by_cases h0 : cfg.val r = 0
    · -- `v_r = 0`: branch to `q0`
      have hloc : (P.step cfg).loc = q0 := by simp [Prog.step, hP, h0]
      have ⟨hclo, hchi⟩ := abs_le.mp hcb
      rw [h0, Nat.cast_zero, mul_zero, sub_zero] at hclo hchi
      set tm0 : Term (Var Λ) := ⟨3, [.C r, .T cfg.loc, .T cfg.loc]⟩
      have htm0 : tm0.eval x = ((3 + c + 2 * t : ℝ) : WithBot ℝ) := by
        rw [eval_triple, hc, ht]
        simp only [← WithBot.coe_add]
        congr 1; ring
      have heval_q0 : P.maxPlusMap.eval x (.T q0) = ((3 + c + 2 * t : ℝ) : WithBot ℝ) := by
        rw [← htm0]
        refine finset_sup_eq_of_max ?_ ?_
        · simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and]
          exact ⟨cfg.loc, by simp [incomingTerm, hP, tm0]⟩
        · intro tm htm
          simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and] at htm
          obtain ⟨q, hq⟩ := htm
          by_cases hqc : q = cfg.loc
          · subst hqc
            simp only [incomingTerm, hP, ↓reduceIte, Option.some.injEq] at hq
            subst hq; exact le_rfl
          · rw [htm0]
            exact (h.eval_incoming_le_of_ne hEn hz hlead_strong hqc hq).trans
              (WithBot.coe_le_coe.2 (by linarith))
      obtain ⟨t', ht', ht'_lo, _⟩ := hstep.exists_coe heval_q0
      have hq1_le : x' (.T q1) ≤ ((2 + z + 2 * t + ε : ℝ) : WithBot ℝ) := by
        refine hstep.le_coe (Finset.sup_le fun tm htm => ?_)
        simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and] at htm
        obtain ⟨q, hq⟩ := htm
        by_cases hqc : q = cfg.loc
        · subst hqc
          simp only [incomingTerm, hP, hne, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          rw [eval_triple, hz, ht]
          simp only [← WithBot.coe_add, WithBot.coe_le_coe, Nat.cast_ofNat]
          linarith
        · exact (h.eval_incoming_le_of_ne hEn hz hlead_strong hqc hq).trans
            (WithBot.coe_le_coe.2 (by linarith))
      refine ⟨⟨z', hz', hctr', ?_, fun p hp _ => hoth_far p hp⟩⟩
      refine ⟨t', by rw [hloc]; exact ht', fun q hq => ?_,
        fun hnt' => absurd (hloc ▸ htt0) hnt', fun hnt' => absurd (hloc ▸ htt0) hnt'⟩
      rw [hloc] at hq
      by_cases hqq1 : q = q1
      · subst hqq1
        exact hq1_le.trans (WithBot.coe_le_coe.2 (by linarith))
      · exact (hfar q hq hqq1).trans (WithBot.coe_le_coe.2 (by linarith))
    · -- `v_r ≥ 1`: branch to `q1`
      have hloc : (P.step cfg).loc = q1 := by simp [Prog.step, hP, h0]
      have hv1 : (1 : ℝ) ≤ (cfg.val r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have ⟨hclo, _⟩ := abs_le.mp hcb
      set tm1 : Term (Var Λ) := ⟨2, [.Z, .T cfg.loc, .T cfg.loc]⟩
      have htm1 : tm1.eval x = ((2 + z + 2 * t : ℝ) : WithBot ℝ) := by
        rw [eval_triple, hz, ht]
        simp only [← WithBot.coe_add]
        congr 1; ring
      have heval_q1 : P.maxPlusMap.eval x (.T q1) = ((2 + z + 2 * t : ℝ) : WithBot ℝ) := by
        rw [← htm1]
        refine finset_sup_eq_of_max ?_ ?_
        · simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and]
          exact ⟨cfg.loc, by simp [incomingTerm, hP, hne, tm1]⟩
        · intro tm htm
          simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and] at htm
          obtain ⟨q, hq⟩ := htm
          by_cases hqc : q = cfg.loc
          · subst hqc
            simp only [incomingTerm, hP, hne, ↓reduceIte, Option.some.injEq] at hq
            subst hq; exact le_rfl
          · rw [htm1]
            exact (h.eval_incoming_le_of_ne hEn hz hlead_strong hqc hq).trans
              (WithBot.coe_le_coe.2 (by linarith))
      obtain ⟨t', ht', ht'_lo, _⟩ := hstep.exists_coe heval_q1
      have hq0_le : x' (.T q0) ≤ ((1 + z + En + 2 * t + ε : ℝ) : WithBot ℝ) := by
        refine hstep.le_coe (Finset.sup_le fun tm htm => ?_)
        simp only [maxPlusMap, Finset.mem_filterMap, Finset.mem_univ, true_and] at htm
        obtain ⟨q, hq⟩ := htm
        by_cases hqc : q = cfg.loc
        · subst hqc
          simp only [incomingTerm, hP, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          rw [eval_triple, hc, ht]
          simp only [← WithBot.coe_add, WithBot.coe_le_coe, Nat.cast_ofNat]
          linarith
        · exact (h.eval_incoming_le_of_ne hEn hz hlead_strong hqc hq).trans
            (WithBot.coe_le_coe.2 (by linarith))
      refine ⟨⟨z', hz', hctr', ?_, fun p hp _ => hoth_far p hp⟩⟩
      refine ⟨t', by rw [hloc]; exact ht', fun q hq => ?_,
        fun hnt' => absurd (hloc ▸ htt1) hnt', fun hnt' => absurd (hloc ▸ htt1) hnt'⟩
      rw [hloc] at hq
      by_cases hqq0 : q = q0
      · subst hqq0
        exact hq0_le.trans (WithBot.coe_le_coe.2 (by linarith))
      · exact (hfar q hqq0 hq).trans (WithBot.coe_le_coe.2 (by linarith))

/-- Start point of the map of a machine for configuration `(q; v_0, v_1)` with
`N = 2 max(v_0, v_1) + 1`: `z = N`, `c_r = N - 2 v_r`, `t_q = N + 1`, and `t_p = N - 1` for
`p ≠ q`. -/
noncomputable def maxPlusStart (cfg : Config Λ) : Var Λ → WithBot ℝ
  | .Z => (((2 * max (cfg.val 0) (cfg.val 1) + 1 : ℕ) : ℝ) : WithBot ℝ)
  | .C r => (((2 * max (cfg.val 0) (cfg.val 1) + 1 - 2 * cfg.val r : ℕ) : ℝ) : WithBot ℝ)
  | .T p =>
      if p = cfg.loc then (((2 * max (cfg.val 0) (cfg.val 1) + 2 : ℕ) : ℝ) : WithBot ℝ)
      else (((2 * max (cfg.val 0) (cfg.val 1) : ℕ) : ℝ) : WithBot ℝ)

omit [Fintype Λ] in
theorem invariant_start (P : Prog Λ) {E : ℝ} (hE0 : 0 ≤ E) (cfg : Config Λ) :
    P.Invariant E 0 cfg (maxPlusStart cfg) := by
  refine ⟨⟨((2 * max (cfg.val 0) (cfg.val 1) + 1 : ℕ) : ℝ), rfl, fun r => ?_, ?_,
    fun p _ hp => ?_⟩⟩
  · refine ⟨((2 * max (cfg.val 0) (cfg.val 1) + 1 - 2 * cfg.val r : ℕ) : ℝ), rfl, ?_⟩
    have hr : 2 * cfg.val r ≤ 2 * max (cfg.val 0) (cfg.val 1) + 1 := by
      have : cfg.val r ≤ max (cfg.val 0) (cfg.val 1) := by fin_cases r <;> simp
      omega
    have hsub : ((2 * max (cfg.val 0) (cfg.val 1) + 1 - 2 * cfg.val r : ℕ) : ℝ) =
        ((2 * max (cfg.val 0) (cfg.val 1) + 1 : ℕ) : ℝ) - (2 * cfg.val r : ℕ) := Nat.cast_sub hr
    rw [hsub]
    push_cast
    simp
  · refine ⟨((2 * max (cfg.val 0) (cfg.val 1) + 2 : ℕ) : ℝ), by simp [maxPlusStart],
      fun q hq => ?_, fun _ q hq => ?_, fun _ => ?_⟩
    · simp only [maxPlusStart, ite_eq_right hq, WithBot.coe_le_coe]
      push_cast; linarith
    · simp only [maxPlusStart, ite_eq_right hq, WithBot.coe_le_coe]
      push_cast; linarith
    · push_cast; linarith
  · simp only [maxPlusStart, ite_eq_right hp, WithBot.coe_le_coe]
    push_cast; linarith

/-- **Simulation with errors:** along any safe run of a normal-form program `P`,
every pseudo-orbit of `P.maxPlusMap` from `maxPlusStart cfg` with total error `0 ≤ E < 1 / 7`
satisfies `P.Invariant` at every step `n`. -/
theorem invariant_pseudoOrbit {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    {E : ℝ} (hE0 : 0 ≤ E) (hE : E < 1 / 7)
    {ε : ℕ → ℝ} (hbud : ErrorBudget ε E) {x : ℕ → Var Λ → WithBot ℝ}
    (hx0 : x 0 = maxPlusStart cfg) (horb : PseudoOrbit P.maxPlusMap ε x) (n : ℕ) :
    P.Invariant E (∑ k ∈ Finset.range n, ε k) (P.run cfg n) (x n) := by
  induction n with
  | zero =>
    simpa [hx0] using invariant_start P hE0 cfg
  | succ n ih =>
    have hEn : 0 ≤ ∑ k ∈ Finset.range n, ε k := Finset.sum_nonneg fun k _ => hbud.1 k
    have hsum : (∑ k ∈ Finset.range n, ε k) + ε n ≤ E := by
      rw [← Finset.sum_range_succ]; exact hbud.2 (n + 1)
    rw [Finset.sum_range_succ, run_succ]
    exact ih.step hNF hE hEn (hbud.1 n) hsum (hsafe n) (horb n)

omit [Fintype Λ] [DecidableEq Λ] in
/-- Readout consequence of the simulation with errors: for every non-test-target `p`,
`cfg.loc = p` iff `z < t_p`, and `cfg.loc ≠ p` iff `t_p < z`. -/
theorem Invariant.lt_iff {P : Prog Λ} {E En : ℝ} {cfg : Config Λ} {x : Var Λ → WithBot ℝ}
    (hE : E < 1 / 7) (h : P.Invariant E En cfg x) {p : Λ} (hp : ¬ P.IsTestTarget p) :
    (cfg.loc = p ↔ x .Z < x (.T p)) ∧ (cfg.loc ≠ p ↔ x (.T p) < x .Z) := by
  obtain ⟨z, hz, _, ⟨t, ht, _, _, hcur_hi⟩, hother⟩ := h.state
  have hgt_of_eq : cfg.loc = p → x .Z < x (.T p) := by
    rintro rfl
    rw [hz, ht, WithBot.coe_lt_coe]
    linarith [hcur_hi hp]
  have hlt_of_ne : cfg.loc ≠ p → x (.T p) < x .Z := by
    intro hne
    have hlt : ((z - (1 - 7 * E) : ℝ) : WithBot ℝ) < (z : WithBot ℝ) :=
      WithBot.coe_lt_coe.2 (by linarith)
    exact lt_of_le_of_lt (hother p hp (Ne.symm hne)) (hz ▸ hlt)
  refine ⟨⟨hgt_of_eq, fun hlt => ?_⟩, ⟨hlt_of_ne, fun hlt => ?_⟩⟩
  · by_contra hne
    exact not_lt.mpr (hlt_of_ne hne).le hlt
  · intro heq
    exact not_lt.mpr (hgt_of_eq heq).le hlt

/-! ## Simulation by a polynomial map: instantiation with `m = max |Λ| 2` and base `B = m^20` -/

/-- The bound `m = max |Λ| 2` on the number of terms per coordinate. -/
def maxTerms (Λ : Type) [Fintype Λ] : ℕ :=
  max (Fintype.card Λ) 2

/-- The base `B = m^20` of the simulation by a polynomial map. -/
def base (Λ : Type) [Fintype Λ] : ℕ :=
  maxTerms Λ ^ 20

omit [DecidableEq Λ] in
theorem two_le_maxTerms : 2 ≤ maxTerms Λ :=
  le_max_right _ _

omit [DecidableEq Λ] in
theorem card_le_maxTerms : Fintype.card Λ ≤ maxTerms Λ :=
  le_max_left _ _

omit [DecidableEq Λ] in
theorem two_le_base : 2 ≤ base Λ :=
  two_le_maxTerms.trans (Nat.le_self_pow (by norm_num) _)

/-- Positive integer start point of the simulation by a polynomial map for configuration
`(q; v_0, v_1)` with `B = m^20` and `N = 2 max(v_0, v_1) + 1`: `b = B`, `Z = B^N`,
`C_r = B^(N - 2 v_r)`, `T_q = B^(N + 1)`, and `T_p = B^(N - 1)` for `p ≠ q`. -/
def startNat (cfg : Config Λ) : Option (Var Λ) → ℕ
  | none => base Λ
  | some .Z => base Λ ^ (2 * max (cfg.val 0) (cfg.val 1) + 1)
  | some (.C r) => base Λ ^ (2 * max (cfg.val 0) (cfg.val 1) + 1 - 2 * cfg.val r)
  | some (.T p) =>
      if p = cfg.loc then base Λ ^ (2 * max (cfg.val 0) (cfg.val 1) + 2)
      else base Λ ^ (2 * max (cfg.val 0) (cfg.val 1))

theorem lengths_startNat (cfg : Config Λ) :
    lengths (base Λ) 0 (startNat cfg) = maxPlusStart cfg := by
  funext v
  cases v with
  | Z => exact length_pow_zero two_le_base _
  | C r => exact length_pow_zero two_le_base _
  | T p =>
    simp only [lengths, startNat, maxPlusStart]
    split_ifs <;> exact length_pow_zero two_le_base _

/-- The simulation invariant holds at every step along the lifted orbit from `startNat cfg`
with `E = 1 / 10`. -/
theorem invariant_orbit {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) :
    P.Invariant (1 / 10) (∑ k ∈ Finset.range n, stepErr (maxTerms Λ) (base Λ) k) (P.run cfg n)
      (lengths (base Λ) n ((P.maxPlusMap.lift)^[n] (startNat cfg))) := by
  have hm : 2 ≤ maxTerms Λ := two_le_maxTerms
  have hB : 2 ≤ base Λ := two_le_base
  have hEB : 2 * Real.log (maxTerms Λ : ℝ) / Real.log (base Λ : ℝ) ≤ 1 / 10 := by
    have h := two_log_div_log_pow_le (m := maxTerms Λ) (B := base Λ) (K := 20) hm (by norm_num)
      le_rfl
    linarith
  have hbud : ErrorBudget (stepErr (maxTerms Λ) (base Λ)) (1 / 10) :=
    errorBudget_stepErr hm hB hEB
  have horb := lengths_lemma P.maxPlusMap hB (by omega)
    (fun v => (P.maxPlusMap_card_le v).trans card_le_maxTerms) (X0 := startNat cfg) rfl
  exact invariant_pseudoOrbit hNF cfg hsafe (by norm_num) (by norm_num) hbud
    (lengths_startNat cfg) horb n

theorem Z_pos {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) :
    0 < (P.maxPlusMap.lift)^[n] (startNat cfg) (some .Z) := by
  obtain ⟨z, hz, _⟩ := (invariant_orbit hNF cfg hsafe n).state
  by_contra h0
  have h0' : (P.maxPlusMap.lift)^[n] (startNat cfg) (some .Z) = 0 := by omega
  unfold lengths at hz
  rw [h0', Nat.cast_zero, length_zero] at hz
  exact WithBot.bot_ne_coe hz

/-- **Simulation by a polynomial map:** for every non-test-target `p` and every `n`,
the program is at `p` after `n` steps iff `Z(n) < T_p(n)` along the lifted orbit. -/
theorem loc_eq_iff {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) {p : Λ} (hp : ¬ P.IsTestTarget p) :
    (P.run cfg n).loc = p ↔
      (P.maxPlusMap.lift)^[n] (startNat cfg) (some .Z) <
        (P.maxPlusMap.lift)^[n] (startNat cfg) (some (.T p)) := by
  rw [((invariant_orbit hNF cfg hsafe n).lt_iff (by norm_num) hp).1]
  unfold lengths
  rw [length_lt_iff two_le_base n (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast Iff.rfl

/-- **Simulation by a polynomial map (separation):** along the lifted orbit, `Z(n) ≠ T_p(n)` for
every non-test-target `p` and every `n`. -/
theorem Z_ne_T {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) {p : Λ} (hp : ¬ P.IsTestTarget p) :
    (P.maxPlusMap.lift)^[n] (startNat cfg) (some .Z) ≠
      (P.maxPlusMap.lift)^[n] (startNat cfg) (some (.T p)) := by
  by_cases e : (P.run cfg n).loc = p
  · exact ((loc_eq_iff hNF cfg hsafe n hp).mp e).ne
  · have hlt := ((invariant_orbit hNF cfg hsafe n).lt_iff (by norm_num) hp).2.mp e
    unfold lengths at hlt
    rw [length_lt_iff two_le_base n (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hlt
    have hlt' : (P.maxPlusMap.lift)^[n] (startNat cfg) (some (.T p)) <
        (P.maxPlusMap.lift)^[n] (startNat cfg) (some .Z) := by exact_mod_cast hlt
    exact hlt'.ne'

end Prog

end PolynomialPositivity
