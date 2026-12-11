module

public import PolynomialPositivity.Main
public import PolynomialPositivity.Quadratic
public import PolynomialPositivity.TwoCounter
public import Start.MinskyUndecidable

/-!
# Corollary 2 and Section 5: undecidability theorems

Every theorem below is stated using Mathlib definitions only (`MvPolynomial`, `MvPolynomial.eval`,
`totalDegree`, `IsHomogeneous`, `coeff`, `Nat.iterate`, `ComputablePred`):

* `exists_lengths_map_reach_undecidable`: comparison for the lifted map `G` (total degree `≤ 12`,
  coefficients in `{0, 1, 2}`);
* `exists_polynomial_map_reach_undecidable`: comparison for a homogeneous degree-12 map with
  coefficients in `{0, 1, 2}`;
* `exists_polynomial_map_positivity_undecidable`: Positivity (`0 ≤ X_i(n)`) for a homogeneous
  degree-12 map;
* `exists_polynomial_map_strict_positivity_undecidable`: strict Positivity (`0 < X_i(n)`) for a
  homogeneous degree-12 map;
* `exists_quadratic_map_reach_undecidable`: comparison for a homogeneous degree-2 map with
  coefficients in `{0, 1}`;
* `exists_quadratic_map_positivity_undecidable`: Positivity (`0 ≤ X_i(n)`) for a homogeneous
  degree-2 map with coefficients in `{-1, 0, 1}`;
* `exists_quadratic_map_strict_positivity_undecidable`: strict Positivity (`0 < X_i(n)`) for a
  homogeneous degree-2 map with coefficients in `{-1, 0, 1}`.
-/

@[expose] public section

namespace PolynomialPositivity

open FsubGhelli

/-! ## Computability and primitive recursion helpers -/

/-- A computable predicate composed with a computable function is computable. -/
theorem computablePred_comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop}
    (hp : ComputablePred p) {f : α → β} (hf : Computable f) : ComputablePred fun a => p (f a) := by
  obtain ⟨hd, hc⟩ := hp
  exact ⟨fun a => hd (f a), hc.comp hf⟩

private theorem computable_fin_of_primrec {α σ : Type} [Primcodable α] [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (f : α → σ → ℤ) (hf : ∀ v, Primrec fun a => f a v) :
    Computable fun a : α => fun i : Fin (Fintype.card σ) => f a (e.symm i) :=
  (Primrec.fin_curry.2 (Primrec.fin_curry₁.2 fun i => hf (e.symm i)).swap).to_comp

private theorem primrec_natCast_int : Primrec fun n : ℕ => (n : ℤ) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun _ => rfl)

private theorem primrec_natSub_int : Primrec fun ab : ℕ × ℕ => (ab.1 : ℤ) - (ab.2 : ℤ) := by
  refine Primrec.encode_iff.1 ?_
  have hle : PrimrecPred fun ab : ℕ × ℕ => ab.2 ≤ ab.1 :=
    PrimrecRel.comp Primrec.nat_le Primrec.snd Primrec.fst
  have h1 : Primrec fun ab : ℕ × ℕ => 2 * (ab.1 - ab.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
  have h2 : Primrec fun ab : ℕ × ℕ => 2 * (ab.2 - ab.1 - 1) + 1 :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine (Primrec.ite hle h1 h2).of_eq fun ⟨a, b⟩ => ?_
  by_cases h : b ≤ a
  · rw [ite_eq_left h]
    have heq : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
    rw [heq]; change 2 * (a - b) = 2 * (a - b); rfl
  · rw [ite_eq_right h]
    have heq : (a : ℤ) - (b : ℤ) = Int.negSucc (b - a - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [heq]; change 2 * (b - a - 1) + 1 = 2 * (b - a - 1) + 1; rfl

private theorem primrec_max : Primrec fun ab : ℕ × ℕ => max ab.1 ab.2 :=
  (Primrec.nat_add.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd Primrec.fst)).of_eq
    fun ⟨a, b⟩ => by omega

private theorem primrec_finset_sum {α : Type} (s : Finset α) (f : α → ℕ × ℕ → ℕ)
    (hf : ∀ a ∈ s, Primrec (f a)) :
    Primrec fun ab : ℕ × ℕ => ∑ a ∈ s, f a ab := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Primrec.const 0).of_eq fun _ => by simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact (Primrec.nat_add.comp h1 h2).of_eq fun ab => by rw [Finset.sum_insert ha]

/-! ## The universal machine and its start points -/

/-- The universal two-counter machine of `third_party/lambda-computability` as a `Machine`. -/
noncomputable def universalMachine : Machine (Fin (Minsky.Universal.M_u.length + 1)) :=
  Machine.ofCM Minsky.Universal.M_u

/-- The locations of the compiled universal machine. -/
abbrev ULoc : Type :=
  Loc (Fin (Minsky.Universal.M_u.length + 1))

/-- The halting location of the compiled universal machine. -/
noncomputable abbrev haltLoc : ULoc :=
  .main (Fin.last Minsky.Universal.M_u.length)

/-- Variables of the lifted polynomial map of the universal machine. -/
abbrev ULenVar : Type := Option (Var ULoc)

/-- Variables of the homogeneous degree-12 map of the universal machine. -/
abbrev UHomVar : Type := HomVar ULoc

/-- Variables of the homogeneous degree-2 map of the universal machine. -/
abbrev UQuadVar : Type := QuadVar ULoc

/-- Configuration `(0; v_0, v_1)` of the universal machine. -/
noncomputable def universalConfig (v : ℕ × ℕ) : Config (Fin (Minsky.Universal.M_u.length + 1)) :=
  ⟨0, ![v.1, v.2]⟩

/-- The lifted polynomial map of the universal machine. -/
noncomputable def universalPoly : ULenVar → MvPolynomial ULenVar ℤ :=
  universalMachine.poly

/-- Start point of `universalPoly` for initial counter values `(v_0, v_1)`. -/
noncomputable def universalStart (v : ℕ × ℕ) : ULenVar → ℤ :=
  Machine.start (universalConfig v)

/-- The homogeneous degree-12 map of the universal machine. -/
noncomputable def universalHomPoly : UHomVar → MvPolynomial UHomVar ℤ :=
  universalMachine.homPoly

/-- Start point of `universalHomPoly` for initial counter values `(v_0, v_1)`. -/
noncomputable def universalHomStart (v : ℕ × ℕ) : UHomVar → ℤ :=
  Machine.homStart (universalConfig v)

/-- The homogeneous degree-2 map of the universal machine. -/
noncomputable def universalQuadPoly : UQuadVar → MvPolynomial UQuadVar ℤ :=
  universalMachine.quadPoly

/-- Pre-filled start point of `universalQuadPoly` for initial counter values `(v_0, v_1)`. -/
noncomputable def universalQuadStart (v : ℕ × ℕ) : UQuadVar → ℤ :=
  universalMachine.quadStart (universalConfig v)

private theorem primrec_homStartNat (u : UHomVar) :
    Primrec fun v : ℕ × ℕ => Prog.homStartNat (Machine.embed (universalConfig v)) u := by
  have hm : Primrec fun v : ℕ × ℕ => 2 * max v.1 v.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) primrec_max
  have hN : Primrec fun v : ℕ × ℕ => 2 * max v.1 v.2 + 1 :=
    Primrec.nat_add.comp hm (Primrec.const 1)
  have hpow : ∀ {e : ℕ × ℕ → ℕ}, Primrec e →
      Primrec fun v : ℕ × ℕ => Prog.base ULoc ^ e v :=
    fun he => (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const _) he
  cases u with
  | Z => exact (hpow hN).of_eq fun _ => rfl
  | U => exact (hpow hm).of_eq fun _ => rfl
  | C r =>
    fin_cases r
    · exact (hpow (Primrec.nat_sub.comp hN
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))).of_eq fun _ => rfl
    · exact (hpow (Primrec.nat_sub.comp hN
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).of_eq fun _ => rfl
  | T q =>
    by_cases hq : q = .main 0
    · exact (hpow (Primrec.nat_add.comp hm (Primrec.const 2))).of_eq fun v => by
        simp [Prog.homStartNat, Machine.embed, universalConfig, hq]
    · exact (hpow hm).of_eq fun v => by
        simp [Prog.homStartNat, Machine.embed, universalConfig, hq]

private theorem primrec_universalHomStart (u : UHomVar) :
    Primrec fun v : ℕ × ℕ => universalHomStart v u :=
  primrec_natCast_int.comp (primrec_homStartNat u)

private theorem primrec_universalStart (w : ULenVar) :
    Primrec fun v : ℕ × ℕ => universalStart v w := by
  cases w with
  | none => exact (Primrec.const (Prog.base ULoc : ℤ)).of_eq fun _ => rfl
  | some u =>
    refine (primrec_universalHomStart u.toHom).of_eq fun v => ?_
    cases u <;> rfl

private theorem primrec_quadStartNat (w : UQuadVar) :
    Primrec fun v : ℕ × ℕ =>
      universalMachine.compile.quadStartOf
        (Prog.homStartNat (Machine.embed (universalConfig v))) w := by
  have hQ1 : ∀ u, Primrec fun v : ℕ × ℕ =>
      Prog.Q1 (Prog.homStartNat (Machine.embed (universalConfig v))) u := fun u => by
    cases u <;> exact Primrec.nat_mul.comp (primrec_homStartNat _) (primrec_homStartNat _)
  have hQ2 : ∀ u, Primrec fun v : ℕ × ℕ =>
      universalMachine.compile.Q2
        (Prog.Q1 (Prog.homStartNat (Machine.embed (universalConfig v)))) u := by
    intro u
    cases u with
    | Z4 | Z3U | Z2U2 | Z2UC _ => exact Primrec.nat_mul.comp (hQ1 _) (hQ1 _)
    | MZ =>
      refine primrec_finset_sum Finset.univ _ fun q _ => ?_
      cases hb : (universalMachine.compile.instr q).holdsZ
      · exact (Primrec.nat_mul.comp (hQ1 .ZZ) (hQ1 (.TT q))).of_eq fun _ => by simp
      · exact (Primrec.nat_mul.comp (hQ1 .UU) (hQ1 (.TT q))).of_eq fun _ => by simp
    | MC r =>
      refine primrec_finset_sum Finset.univ _ fun q _ => ?_
      cases hb : (universalMachine.compile.instr q).holdsC r
      · exact (Primrec.nat_mul.comp (hQ1 .ZZ) (hQ1 (.TT q))).of_eq fun _ => by simp
      · exact (Primrec.nat_mul.comp (hQ1 .UU) (hQ1 (.TT q))).of_eq fun _ => by simp
    | A p =>
      have hite : ∀ {P : Prop} [Decidable P] {f : ℕ × ℕ → ℕ}, Primrec f →
          Primrec fun v : ℕ × ℕ => if P then f v else 0 := by
        intro P _ f hf
        by_cases hP : P
        · exact hf.of_eq fun _ => by simp [hP]
        · exact (Primrec.const 0).of_eq fun _ => by simp [hP]
      refine primrec_finset_sum Finset.univ _ fun q _ => ?_
      unfold Prog.contribQ2
      cases universalMachine.compile.instr q with
      | add _ _ | sub _ _ | nop _ =>
        exact hite (Primrec.nat_mul.comp (hQ1 .ZZ) (hQ1 (.TT q)))
      | test r _ _ =>
        exact Primrec.nat_add.comp
          (hite (Primrec.nat_mul.comp (hQ1 (.ZC r)) (hQ1 (.TT q))))
          (hite (Primrec.nat_mul.comp (hQ1 .ZU) (hQ1 (.TT q))))
  cases w with
  | s0 u => exact primrec_homStartNat u
  | s1 u => exact hQ1 u
  | s2 u => exact hQ2 u
  | s3 u => cases u <;> exact Primrec.nat_mul.comp (hQ2 _) (hQ2 _)

private theorem primrec_universalQuadStart (w : UQuadVar) :
    Primrec fun v : ℕ × ℕ => universalQuadStart v w :=
  primrec_natCast_int.comp (primrec_quadStartNat w)

private theorem universal_hom_not_halts_iff (v : ℕ × ℕ) :
    ¬ CM.Halts Minsky.Universal.M_u v.1 v.2 ↔
      ∀ n, 0 ≤ polyOrbit universalHomPoly (universalHomStart v) (n + 1) .Z -
        polyOrbit universalHomPoly (universalHomStart v) (n + 1) (.T haltLoc) := by
  rw [← Machine.ofCM_halts_iff]
  constructor
  · intro h n
    exact (universalMachine.hom_not_halts_iff_forall_nonneg _
      (Machine.ofCM_instr_eq_halt_iff _)).1 h (n + 1)
  · intro h hH
    obtain ⟨N, hN⟩ := (universalMachine.hom_halts_iff_eventually _
      (Machine.ofCM_instr_eq_halt_iff _)).1 hH
    have h1 := h N
    have h2 : polyOrbit universalHomPoly (universalHomStart v) (N + 1) .Z <
        polyOrbit universalHomPoly (universalHomStart v) (N + 1) (.T haltLoc) :=
      hN (N + 1) (Nat.le_succ N)
    linarith

/-! ## Degree-12 undecidability theorems (Corollary 2 and Section 5) -/

/-- **Corollary 2(1) for the lifted map `G` (Section 5):** there are `k`, a polynomial map `G` of
total degree at most `12` with coefficients in `{0, 1, 2}`, and two coordinates `i`, `j` such that
whether `G^n(X)_j < G^n(X)_i` for some `n` is undecidable. -/
theorem exists_lengths_map_reach_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).totalDegree ≤ 12) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1, 2} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∃ n, ((fun y v => MvPolynomial.eval y (G v))^[n] x) j <
          ((fun y v => MvPolynomial.eval y (G v))^[n] x) i := by
  let e := Fintype.equivFin ULenVar
  refine ⟨Fintype.card ULenVar, renameMap e universalPoly, e (some (.T haltLoc)), e (some .Z),
    fun v => (MvPolynomial.totalDegree_rename_le e _).trans
      (universalMachine.poly_totalDegree_le (e.symm v)),
    fun v d => by rw [renameMap_coeff]; exact universalMachine.poly_coeff_mem (e.symm v) _,
    fun h => ?_⟩
  have hf := computable_fin_of_primrec e universalStart primrec_universalStart
  refine Minsky.Universal.cm_halts_undecidable
    (ComputablePred.of_eq (computablePred_comp h hf) fun v => ?_)
  change (∃ n, polyOrbit (renameMap e universalPoly) (fun t => universalStart v (e.symm t)) n
      (e (some .Z)) < polyOrbit (renameMap e universalPoly)
      (fun t => universalStart v (e.symm t)) n (e (some (.T haltLoc)))) ↔ _
  simp only [polyOrbit_renameMap, Equiv.symm_apply_apply]
  rw [← Machine.ofCM_halts_iff]
  exact (universalMachine.halts_iff _ (Machine.ofCM_instr_eq_halt_iff _)).symm

/-- **Corollary 2(1) for homogeneous maps (Section 4):** comparison is undecidable for a fixed
homogeneous degree-12 polynomial map with coefficients in `{0, 1, 2}`. -/
theorem exists_polynomial_map_reach_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1, 2} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∃ n, ((fun y v => MvPolynomial.eval y (G v))^[n] x) j <
          ((fun y v => MvPolynomial.eval y (G v))^[n] x) i := by
  let e := Fintype.equivFin UHomVar
  refine ⟨Fintype.card UHomVar, renameMap e universalHomPoly, e (.T haltLoc), e .Z,
    fun v => (universalMachine.homPoly_isHomogeneous (e.symm v)).rename_isHomogeneous,
    fun v d => by rw [renameMap_coeff]; exact universalMachine.homPoly_coeff_mem (e.symm v) _,
    fun h => ?_⟩
  have hf := computable_fin_of_primrec e universalHomStart primrec_universalHomStart
  refine Minsky.Universal.cm_halts_undecidable
    (ComputablePred.of_eq (computablePred_comp h hf) fun v => ?_)
  change (∃ n, polyOrbit (renameMap e universalHomPoly) (fun t => universalHomStart v (e.symm t)) n
      (e .Z) < polyOrbit (renameMap e universalHomPoly) (fun t => universalHomStart v (e.symm t)) n
      (e (.T haltLoc))) ↔ _
  simp only [polyOrbit_renameMap, Equiv.symm_apply_apply]
  rw [← Machine.ofCM_halts_iff]
  exact (universalMachine.hom_halts_iff _ (Machine.ofCM_instr_eq_halt_iff _)).symm

/-- **Corollary 2(2) (Positivity):** there are `k`, a homogeneous degree-12 polynomial map `G` over
`ℤ`, and a coordinate `i` such that whether `0 ≤ G^n(X)_i` for all `n` is undecidable. -/
theorem exists_polynomial_map_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 ≤ ((fun y v => MvPolynomial.eval y (G v))^[n] x) i := by
  let e := Fintype.equivFin (Option UHomVar)
  refine ⟨Fintype.card (Option UHomVar), renameMap e (diffMap universalHomPoly (.T haltLoc) .Z),
    e none,
    fun v => (diffMap_isHomogeneous universalMachine.homPoly_isHomogeneous
      (e.symm v)).rename_isHomogeneous,
    fun h => ?_⟩
  have hcoord : ∀ o : Option UHomVar,
      Primrec fun v : ℕ × ℕ => diffStart (universalHomStart v) 0 o := fun o => by
    cases o with
    | none => exact (Primrec.const (0 : ℤ)).of_eq fun _ => rfl
    | some u => exact (primrec_universalHomStart u).of_eq fun _ => rfl
  have hf := computable_fin_of_primrec e (fun v => diffStart (universalHomStart v) 0) hcoord
  have h1 : ComputablePred fun v : ℕ × ℕ => ¬ CM.Halts Minsky.Universal.M_u v.1 v.2 := by
    refine ComputablePred.of_eq (computablePred_comp h hf) fun v => ?_
    change (∀ n, 0 ≤ polyOrbit (renameMap e (diffMap universalHomPoly (.T haltLoc) .Z))
      (fun t => diffStart (universalHomStart v) 0 (e.symm t)) n (e none)) ↔ _
    simp only [polyOrbit_renameMap, Equiv.symm_apply_apply]
    rw [universal_hom_not_halts_iff]
    constructor
    · intro hn n
      have := hn (n + 1)
      rwa [polyOrbit_diffMap_none_succ] at this
    · intro hn n
      cases n with
      | zero => exact le_rfl
      | succ n => rw [polyOrbit_diffMap_none_succ]; exact hn n
  exact Minsky.Universal.cm_halts_undecidable (h1.not.of_eq fun _ => not_not)

/-- **Strict Positivity (Section 4):** there are `k`, a homogeneous degree-12 polynomial map `G`
over `ℤ`, and a coordinate `i` such that whether `0 < G^n(X)_i` for all `n` is undecidable. -/
theorem exists_polynomial_map_strict_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 < ((fun y v => MvPolynomial.eval y (G v))^[n] x) i := by
  let e := Fintype.equivFin (Option UHomVar)
  refine ⟨Fintype.card (Option UHomVar), renameMap e (diffMap universalHomPoly (.T haltLoc) .Z),
    e none,
    fun v => (diffMap_isHomogeneous universalMachine.homPoly_isHomogeneous
      (e.symm v)).rename_isHomogeneous,
    fun h => ?_⟩
  have hdiff : Primrec fun v : ℕ × ℕ => universalHomStart v .Z - universalHomStart v (.T haltLoc) :=
    (primrec_natSub_int.comp
      (Primrec.pair (primrec_homStartNat .Z) (primrec_homStartNat (.T haltLoc)))).of_eq fun _ => rfl
  have hcoord : ∀ o : Option UHomVar,
      Primrec fun v : ℕ × ℕ =>
        diffStart (universalHomStart v)
          (universalHomStart v .Z - universalHomStart v (.T haltLoc)) o := fun o => by
    cases o with
    | none => exact hdiff.of_eq fun _ => rfl
    | some u => exact (primrec_universalHomStart u).of_eq fun _ => rfl
  have hf := computable_fin_of_primrec e
    (fun v => diffStart (universalHomStart v)
      (universalHomStart v .Z - universalHomStart v (.T haltLoc))) hcoord
  have h1 : ComputablePred fun v : ℕ × ℕ => ¬ CM.Halts Minsky.Universal.M_u v.1 v.2 := by
    refine ComputablePred.of_eq (computablePred_comp h hf) fun v => ?_
    change (∀ n, 0 < polyOrbit (renameMap e (diffMap universalHomPoly (.T haltLoc) .Z))
      (fun t => diffStart (universalHomStart v)
        (universalHomStart v .Z - universalHomStart v (.T haltLoc)) (e.symm t)) n (e none)) ↔ _
    simp only [polyOrbit_renameMap, Equiv.symm_apply_apply, polyOrbit_diffMap_none]
    rw [← Machine.ofCM_halts_iff]
    exact (universalMachine.hom_not_halts_iff_forall_pos _
      (Machine.ofCM_instr_eq_halt_iff _)).symm
  exact Minsky.Universal.cm_halts_undecidable (h1.not.of_eq fun _ => not_not)

/-! ## Degree-2 undecidability theorems (Section 4 "Degree two" and Section 5) -/

/-- **Degree-2 comparison (Section 4):** comparison is undecidable for a fixed homogeneous
degree-2 polynomial map with coefficients in `{0, 1}`. -/
theorem exists_quadratic_map_reach_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).IsHomogeneous 2) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∃ n, ((fun y v => MvPolynomial.eval y (G v))^[n] x) j <
          ((fun y v => MvPolynomial.eval y (G v))^[n] x) i := by
  let e := Fintype.equivFin UQuadVar
  refine ⟨Fintype.card UQuadVar, renameMap e universalQuadPoly, e (.s0 (.T haltLoc)), e (.s0 .Z),
    fun v => (universalMachine.quadPoly_isHomogeneous (e.symm v)).rename_isHomogeneous,
    fun v d => by rw [renameMap_coeff]; exact universalMachine.quadPoly_coeff_mem (e.symm v) _,
    fun h => ?_⟩
  have hf := computable_fin_of_primrec e universalQuadStart primrec_universalQuadStart
  refine Minsky.Universal.cm_halts_undecidable
    (ComputablePred.of_eq (computablePred_comp h hf) fun v => ?_)
  change (∃ n, polyOrbit (renameMap e universalQuadPoly)
      (fun t => universalQuadStart v (e.symm t)) n (e (.s0 .Z)) <
      polyOrbit (renameMap e universalQuadPoly)
        (fun t => universalQuadStart v (e.symm t)) n (e (.s0 (.T haltLoc)))) ↔ _
  simp only [polyOrbit_renameMap, Equiv.symm_apply_apply]
  rw [← Machine.ofCM_halts_iff]
  exact (universalMachine.quad_halts_iff _ (Machine.ofCM_instr_eq_halt_iff _)).symm

/-- **Degree-2 Positivity (Section 4):** Positivity (`0 ≤ G^n(X)_i`) is undecidable for a fixed
homogeneous degree-2 polynomial map with coefficients in `{-1, 0, 1}`. -/
theorem exists_quadratic_map_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 2) ∧
      (∀ v d, (G v).coeff d ∈ ({-1, 0, 1} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 ≤ ((fun y v => MvPolynomial.eval y (G v))^[n] x) i := by
  let e := Fintype.equivFin (Option UQuadVar)
  refine ⟨Fintype.card (Option UQuadVar),
    renameMap e (diffMap universalQuadPoly (.s0 (.T haltLoc)) (.s0 .Z)), e none,
    fun v => (diffMap_isHomogeneous universalMachine.quadPoly_isHomogeneous
      (e.symm v)).rename_isHomogeneous,
    fun v d => by
      rw [renameMap_coeff]
      exact universalMachine.compile.diffMap_quadPoly_coeff_mem universalMachine.compile_NF
        haltLoc (e.symm v) _,
    fun h => ?_⟩
  have hcoord : ∀ o : Option UQuadVar,
      Primrec fun v : ℕ × ℕ => diffStart (universalQuadStart v) 0 o := fun o => by
    cases o with
    | none => exact (Primrec.const (0 : ℤ)).of_eq fun _ => rfl
    | some u => exact (primrec_universalQuadStart u).of_eq fun _ => rfl
  have hf := computable_fin_of_primrec e (fun v => diffStart (universalQuadStart v) 0) hcoord
  have h1 : ComputablePred fun v : ℕ × ℕ => ¬ CM.Halts Minsky.Universal.M_u v.1 v.2 := by
    refine ComputablePred.of_eq (computablePred_comp h hf) fun v => ?_
    change (∀ n, 0 ≤ polyOrbit (renameMap e (diffMap universalQuadPoly (.s0 (.T haltLoc)) (.s0 .Z)))
      (fun t => diffStart (universalQuadStart v) 0 (e.symm t)) n (e none)) ↔ _
    simp only [polyOrbit_renameMap, Equiv.symm_apply_apply]
    rw [← Machine.ofCM_halts_iff]
    change _ ↔ ¬ universalMachine.Halts _
    rw [universalMachine.quad_not_halts_iff_forall_nonneg_succ _ (Machine.ofCM_instr_eq_halt_iff _)]
    constructor
    · intro hn t
      have := hn (t + 1)
      rwa [polyOrbit_diffMap_none_succ] at this
    · intro hn t
      cases t with
      | zero => exact le_rfl
      | succ t => rw [polyOrbit_diffMap_none_succ]; exact hn t
  exact Minsky.Universal.cm_halts_undecidable (h1.not.of_eq fun _ => not_not)

/-- **Degree-2 strict Positivity (Section 4):** strict Positivity (`0 < G^n(X)_i`) is undecidable
for a fixed homogeneous degree-2 polynomial map with coefficients in `{-1, 0, 1}`. -/
theorem exists_quadratic_map_strict_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 2) ∧
      (∀ v d, (G v).coeff d ∈ ({-1, 0, 1} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 < ((fun y v => MvPolynomial.eval y (G v))^[n] x) i := by
  let e := Fintype.equivFin (Option UQuadVar)
  refine ⟨Fintype.card (Option UQuadVar),
    renameMap e (diffMap universalQuadPoly (.s0 (.T haltLoc)) (.s0 .Z)), e none,
    fun v => (diffMap_isHomogeneous universalMachine.quadPoly_isHomogeneous
      (e.symm v)).rename_isHomogeneous,
    fun v d => by
      rw [renameMap_coeff]
      exact universalMachine.compile.diffMap_quadPoly_coeff_mem universalMachine.compile_NF
        haltLoc (e.symm v) _,
    fun h => ?_⟩
  have hdiff : Primrec fun v : ℕ × ℕ =>
      universalQuadStart v (.s0 .Z) - universalQuadStart v (.s0 (.T haltLoc)) :=
    (primrec_natSub_int.comp
      (Primrec.pair (primrec_quadStartNat (.s0 .Z))
        (primrec_quadStartNat (.s0 (.T haltLoc))))).of_eq fun _ => rfl
  have hcoord : ∀ o : Option UQuadVar,
      Primrec fun v : ℕ × ℕ =>
        diffStart (universalQuadStart v)
          (universalQuadStart v (.s0 .Z) - universalQuadStart v (.s0 (.T haltLoc))) o := fun o => by
    cases o with
    | none => exact hdiff.of_eq fun _ => rfl
    | some u => exact (primrec_universalQuadStart u).of_eq fun _ => rfl
  have hf := computable_fin_of_primrec e
    (fun v => diffStart (universalQuadStart v)
      (universalQuadStart v (.s0 .Z) - universalQuadStart v (.s0 (.T haltLoc)))) hcoord
  have h1 : ComputablePred fun v : ℕ × ℕ => ¬ CM.Halts Minsky.Universal.M_u v.1 v.2 := by
    refine ComputablePred.of_eq (computablePred_comp h hf) fun v => ?_
    change (∀ n, 0 < polyOrbit (renameMap e (diffMap universalQuadPoly (.s0 (.T haltLoc)) (.s0 .Z)))
      (fun t => diffStart (universalQuadStart v)
        (universalQuadStart v (.s0 .Z) - universalQuadStart v (.s0 (.T haltLoc)))
        (e.symm t)) n (e none)) ↔ _
    simp only [polyOrbit_renameMap, Equiv.symm_apply_apply, polyOrbit_diffMap_none]
    rw [← Machine.ofCM_halts_iff]
    exact (universalMachine.quad_not_halts_iff_forall_pos _
      (Machine.ofCM_instr_eq_halt_iff _)).symm
  exact Minsky.Universal.cm_halts_undecidable (h1.not.of_eq fun _ => not_not)

end PolynomialPositivity
