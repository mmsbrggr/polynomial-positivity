module

public import PolynomialPositivity.MaxPlusMachine

/-!
# Homogeneous degree-12 polynomial maps

This file formalizes the "Homogeneous maps" variant of the paper. Storing the unit as
the ratio `b = Z / U` with an extra coordinate `U` turns the lifted map `G` into a homogeneous
polynomial map `H` of degree `12` with coefficients in `{0, 1, 2}`:

* `HomVar Λ`: coordinates `Z`, `U`, `C 0`, `C 1`, and `T q` (`q : Λ`).
* `Prog.Φ`, `Prog.H`, `Prog.homPoly`: degree-6 map `Φ` and homogeneous degree-12 map
  `H = (Φ_Y^2, Φ_U^2)`, with `Prog.homPoly_isHomogeneous` and `Prog.homPoly_coeff_mem`.
* `Prog.hom_orbit_bridge`: the homogeneous orbit agrees with the lifted orbit up to a common
  positive factor `k` at every step, with `Z = b · U`.
* Machine-level simulation and positivity equivalences (`Machine.hom_halts_iff`,
  `Machine.hom_not_halts_iff_forall_pos`, `Machine.hom_not_halts_iff_forall_nonneg`,
  `Machine.hom_halts_iff_eventually`, `Machine.hom_halts_iff_eventually_le`).
-/

@[expose] public section

namespace PolynomialPositivity

open MaxPlus

/-- The variables of the homogeneous degree-12 polynomial map of a counter program with locations
`Λ`: ruler `Z`, unit denominator `U` (representing `b = Z / U`), counters `C r`, and locations
`T q`. -/
inductive HomVar (Λ : Type) where
  /-- ruler coordinate `Z` -/
  | Z
  /-- auxiliary coordinate `U` representing the unit as `b = Z / U` -/
  | U
  /-- counter coordinate `C r` -/
  | C (r : Fin 2)
  /-- location coordinate `T q` -/
  | T (q : Λ)
  deriving DecidableEq, Fintype

/-- Embedding of machine variables `Var Λ` into homogeneous variables `HomVar Λ`. -/
def Var.toHom {Λ : Type} : Var Λ → HomVar Λ
  | .Z => .Z
  | .C r => .C r
  | .T q => .T q

private theorem evalLift_triple {σ R : Type} [CommSemiring R] (d : ℕ) (u v w : σ)
    (x : Option σ → R) :
    (⟨d, [u, v, w]⟩ : Term σ).evalLift x = x none ^ d * (x (some u) * x (some v) * x (some w)) := by
  simp only [Term.evalLift, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

namespace Prog

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : Type} [CommSemiring R]

/-- Weight of location `q` in the ruler sum `MZ`: `U^2` if `q` holds `Z` back, else `Z^2`. -/
def wZ (P : Prog Λ) (x : HomVar Λ → R) (q : Λ) : R :=
  if (P.instr q).holdsZ then x .U ^ 2 else x .Z ^ 2

/-- Weight of location `q` in the counter sum `MC r`: `U^2` if `q` holds `C r` back, else `Z^2`. -/
def wC (P : Prog Λ) (x : HomVar Λ → R) (r : Fin 2) (q : Λ) : R :=
  if (P.instr q).holdsC r then x .U ^ 2 else x .Z ^ 2

/-- Ruler sum `∑_q Z^{d_q} U^{2 - d_q} T_q^2` (`d_q ∈ {0, 2}`). -/
def MZ (P : Prog Λ) (x : HomVar Λ → R) : R :=
  ∑ q, P.wZ x q * x (.T q) ^ 2

/-- Counter sum `∑_q Z^{d_{q, r}} U^{2 - d_{q, r}} T_q^2` (`d_{q, r} ∈ {0, 2}`). -/
def MC (P : Prog Λ) (x : HomVar Λ → R) (r : Fin 2) : R :=
  ∑ q, P.wC x r q * x (.T q) ^ 2

/-- Contribution of location `q` to the coordinate `T p` of `Φ`. -/
def contrib (P : Prog Λ) (x : HomVar Λ → R) (q p : Λ) : R :=
  match P.instr q with
  | .add _ next | .sub _ next | .nop next => if next = p then x .Z ^ 4 * x (.T q) ^ 2 else 0
  | .test r q0 q1 =>
      (if q0 = p then x .Z ^ 3 * x (.C r) * x (.T q) ^ 2 else 0) +
        (if q1 = p then x .U * x .Z ^ 3 * x (.T q) ^ 2 else 0)

/-- The homogeneous degree-6 pre-squaring map `Φ` of the homogeneous variant:
`Φ_Y = U^3 L_Y(X, Z / U)` and `Φ_U = (U / Z) Φ_Z`. -/
def Φ (P : Prog Λ) (x : HomVar Λ → R) : HomVar Λ → R
  | .Z => x .Z * x .U * P.MZ x
  | .U => x .U ^ 2 * P.MZ x
  | .C r => x .U * x (.C r) * P.MC x r
  | .T p => ∑ q, P.contrib x q p

/-- The homogeneous degree-12 map `H = ((Φ_Y^2)_Y, Φ_U^2)`. -/
def H (P : Prog Λ) (x : HomVar Λ → R) (v : HomVar Λ) : R :=
  P.Φ x v ^ 2

theorem map_Φ {S : Type} [CommSemiring S] (f : R →+* S) (P : Prog Λ) (x : HomVar Λ → R)
    (v : HomVar Λ) : f (P.Φ x v) = P.Φ (fun w => f (x w)) v := by
  cases v with
  | Z => simp [Φ, MZ, wZ, apply_ite f]
  | U => simp [Φ, MZ, wZ, apply_ite f]
  | C r => simp [Φ, MC, wC, apply_ite f]
  | T p =>
    simp only [Φ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold contrib
    cases P.instr q <;> simp [apply_ite f]

theorem map_H {S : Type} [CommSemiring S] (f : R →+* S) (P : Prog Λ) (x : HomVar Λ → R)
    (v : HomVar Λ) : f (P.H x v) = P.H (fun w => f (x w)) v := by
  simp [H, map_Φ]

/-- The homogeneous degree-12 polynomial map `H` of `P` over `ℤ`. -/
noncomputable def homPoly (P : Prog Λ) (v : HomVar Λ) : MvPolynomial (HomVar Λ) ℤ :=
  P.H (fun w => MvPolynomial.X w) v

theorem eval_homPoly (P : Prog Λ) (x : HomVar Λ → ℤ) (v : HomVar Λ) :
    MvPolynomial.eval x (P.homPoly v) = P.H x v := by
  simp [homPoly, map_H]

theorem polyOrbit_homPoly_natCast (P : Prog Λ) (x : HomVar Λ → ℕ) (n : ℕ) (v : HomVar Λ) :
    polyOrbit P.homPoly (fun w => (x w : ℤ)) n v = ((P.H^[n] x v : ℕ) : ℤ) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have h : polyOrbit P.homPoly (fun w => (x w : ℤ)) n = fun w => ((P.H^[n] x w : ℕ) : ℤ) :=
      funext ih
    rw [polyOrbit_succ, eval_homPoly, h, Function.iterate_succ_apply']
    exact (map_H (Nat.castRingHom ℤ) P (P.H^[n] x) v).symm

/-- Every coordinate of `P.homPoly` is homogeneous of degree `12`. -/
theorem homPoly_isHomogeneous (P : Prog Λ) (v : HomVar Λ) : (P.homPoly v).IsHomogeneous 12 := by
  open MvPolynomial in
  have hX : ∀ w : HomVar Λ, (X w : MvPolynomial (HomVar Λ) ℤ).IsHomogeneous 1 := isHomogeneous_X ℤ
  have h2 : ∀ w : HomVar Λ, ((X w : MvPolynomial (HomVar Λ) ℤ) ^ 2).IsHomogeneous 2 :=
    fun w => by simpa using (hX w).pow 2
  have h3 : ∀ w : HomVar Λ, ((X w : MvPolynomial (HomVar Λ) ℤ) ^ 3).IsHomogeneous 3 :=
    fun w => by simpa using (hX w).pow 3
  have h4 : ∀ w : HomVar Λ, ((X w : MvPolynomial (HomVar Λ) ℤ) ^ 4).IsHomogeneous 4 :=
    fun w => by simpa using (hX w).pow 4
  have hite : ∀ (c : Prop) [Decidable c] {d : ℕ} {φ : MvPolynomial (HomVar Λ) ℤ},
      φ.IsHomogeneous d → (if c then φ else 0).IsHomogeneous d := by
    intro c _ d φ h
    split
    · exact h
    · exact isHomogeneous_zero _ _ _
  have hMZ : (P.MZ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ))).IsHomogeneous 4 := by
    refine IsHomogeneous.sum _ _ _ fun q _ => ?_
    have hw : (P.wZ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) q).IsHomogeneous 2 := by
      unfold wZ; split_ifs <;> exact h2 _
    exact hw.mul (h2 _)
  have hMC : ∀ r, (P.MC (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) r).IsHomogeneous 4 := by
    intro r
    refine IsHomogeneous.sum _ _ _ fun q _ => ?_
    have hw : (P.wC (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) r q).IsHomogeneous 2 := by
      unfold wC; split_ifs <;> exact h2 _
    exact hw.mul (h2 _)
  have hΦ : (P.Φ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) v).IsHomogeneous 6 := by
    cases v with
    | Z => exact ((hX .Z).mul (hX .U)).mul hMZ
    | U => exact (h2 .U).mul hMZ
    | C r => exact ((hX .U).mul (hX (.C r))).mul (hMC r)
    | T p =>
      refine IsHomogeneous.sum _ _ _ fun q _ => ?_
      unfold contrib
      cases P.instr q with
      | add _ _ | sub _ _ | nop _ => exact hite _ ((h4 .Z).mul (h2 (.T q)))
      | test r _ _ =>
        exact (hite _ (((h3 .Z).mul (hX (.C r))).mul (h2 (.T q)))).add
          (hite _ (((hX .U).mul (h3 .Z)).mul (h2 (.T q))))
  exact hΦ.pow 2

/-- Under normal form, every coefficient of `P.homPoly` lies in `{0, 1, 2}`. -/
theorem homPoly_coeff_mem {P : Prog Λ} (hNF : P.NF) (v : HomVar Λ) (d : HomVar Λ →₀ ℕ) :
    (P.homPoly v).coeff d ∈ ({0, 1, 2} : Set ℤ) := by
  open MvPolynomial in
  have hX1 : ∀ w : HomVar Λ, (X w : MvPolynomial (HomVar Λ) ℤ) = monomial (Finsupp.single w 1) 1 :=
    fun _ => rfl
  have hXp : ∀ (w : HomVar Λ) (k : ℕ),
      (X w : MvPolynomial (HomVar Λ) ℤ) ^ k = monomial (Finsupp.single w k) 1 :=
    fun w k => by rw [X_pow_eq_monomial]
  have hT_single : ∀ (q p : Λ),
      Finsupp.single (HomVar.T q) 2 (HomVar.T p) = if p = q then 2 else 0 := by
    intro q p
    by_cases hp : p = q
    · subst hp; simp
    · rw [ite_eq_right hp, Finsupp.single_eq_of_ne (fun h => hp (HomVar.T.inj h))]
  change (P.Φ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) v ^ 2).coeff d ∈ ({0, 1, 2} : Set ℤ)
  cases v with
  | Z =>
    let e : Λ → HomVar Λ →₀ ℕ := fun q =>
      Finsupp.single .Z 1 + Finsupp.single .U 1 +
        (if (P.instr q).holdsZ then Finsupp.single .U 2 else Finsupp.single .Z 2) +
        Finsupp.single (.T q) 2
    have hΦ : P.Φ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) .Z =
        ∑ q ∈ Finset.univ, monomial (e q) 1 := by
      simp only [Φ, MZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold wZ
      cases hb : (P.instr q).holdsZ <;>
        · simp only [e, hb, Bool.false_eq_true, ↓reduceIte, hXp]
          simp only [hX1, monomial_mul_monomial, mul_one, add_assoc]
    rw [hΦ]
    refine sq_sum_monomial_coeff_mem HomVar.T Finset.univ e (fun q _ p => ?_) d
    cases hb : (P.instr q).holdsZ <;> simp [e, hb, hT_single]
  | U =>
    let e : Λ → HomVar Λ →₀ ℕ := fun q =>
      Finsupp.single .U 2 +
        (if (P.instr q).holdsZ then Finsupp.single .U 2 else Finsupp.single .Z 2) +
        Finsupp.single (.T q) 2
    have hΦ : P.Φ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) .U =
        ∑ q ∈ Finset.univ, monomial (e q) 1 := by
      simp only [Φ, MZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold wZ
      cases hb : (P.instr q).holdsZ <;>
        simp only [e, hb, Bool.false_eq_true, ↓reduceIte, hXp,
          monomial_mul_monomial, mul_one, add_assoc]
    rw [hΦ]
    refine sq_sum_monomial_coeff_mem HomVar.T Finset.univ e (fun q _ p => ?_) d
    cases hb : (P.instr q).holdsZ <;> simp [e, hb, hT_single]
  | C r =>
    let e : Λ → HomVar Λ →₀ ℕ := fun q =>
      Finsupp.single .U 1 + Finsupp.single (.C r) 1 +
        (if (P.instr q).holdsC r then Finsupp.single .U 2 else Finsupp.single .Z 2) +
        Finsupp.single (.T q) 2
    have hΦ : P.Φ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) (.C r) =
        ∑ q ∈ Finset.univ, monomial (e q) 1 := by
      simp only [Φ, MC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold wC
      cases hb : (P.instr q).holdsC r <;>
        · simp only [e, hb, Bool.false_eq_true, ↓reduceIte, hXp]
          simp only [hX1, monomial_mul_monomial, mul_one, add_assoc]
    rw [hΦ]
    refine sq_sum_monomial_coeff_mem HomVar.T Finset.univ e (fun q _ p => ?_) d
    cases hb : (P.instr q).holdsC r <;> simp [e, hb, hT_single]
  | T p =>
    let hasEdge : Λ → Bool := fun q =>
      match P.instr q with
      | .add _ next | .sub _ next | .nop next => decide (next = p)
      | .test _ q0 q1 => decide (q0 = p ∨ q1 = p)
    let e : Λ → HomVar Λ →₀ ℕ := fun q =>
      match P.instr q with
      | .add _ _ | .sub _ _ | .nop _ => Finsupp.single .Z 4 + Finsupp.single (.T q) 2
      | .test r q0 _ =>
          if q0 = p then Finsupp.single .Z 3 + Finsupp.single (.C r) 1 + Finsupp.single (.T q) 2
          else Finsupp.single .U 1 + Finsupp.single .Z 3 + Finsupp.single (.T q) 2
    have hΦ : P.Φ (fun w => (X w : MvPolynomial (HomVar Λ) ℤ)) (.T p) =
        ∑ q ∈ Finset.univ.filter (fun q => hasEdge q = true), monomial (e q) 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      cases hq : P.instr q with
      | add _ _ | sub _ _ | nop _ =>
        simp only [contrib, hasEdge, e, hq, decide_eq_true_eq]
        split_ifs <;> simp only [hXp, monomial_mul_monomial, mul_one]
      | test r q0 q1 =>
        have hne : q0 ≠ q1 := (hNF q r q0 q1 hq).1
        simp only [contrib, hasEdge, e, hq, decide_eq_true_eq]
        by_cases h0 : q0 = p
        · have h1 : q1 ≠ p := fun h => hne (h0.trans h.symm)
          simp only [h0, h1, ↓reduceIte, true_or, add_zero, hXp]
          simp only [hX1, monomial_mul_monomial, mul_one]
        · by_cases h1 : q1 = p
          · simp only [h0, h1, ↓reduceIte, or_true, zero_add, hXp]
            simp only [hX1, monomial_mul_monomial, mul_one]
          · simp [h0, h1]
    rw [hΦ]
    refine sq_sum_monomial_coeff_mem HomVar.T _ e (fun q _ p' => ?_) d
    cases hq : P.instr q with
    | add _ _ | sub _ _ | nop _ => simp [e, hq, hT_single]
    | test r q0 q1 =>
      simp only [e, hq]
      by_cases h0 : q0 = p <;> simp [h0, hT_single]

/-! ## Orbit bridge from the lifted map `G` to the homogeneous map `H` -/

/-- Start point for the homogeneous map `H`: agrees with `startNat cfg` on `Var Λ`
and sets `U = Z(0) / B = B^(N - 1)`. -/
def homStartNat (cfg : Config Λ) : HomVar Λ → ℕ
  | .Z => base Λ ^ (2 * max (cfg.val 0) (cfg.val 1) + 1)
  | .U => base Λ ^ (2 * max (cfg.val 0) (cfg.val 1))
  | .C r => base Λ ^ (2 * max (cfg.val 0) (cfg.val 1) + 1 - 2 * cfg.val r)
  | .T p =>
      if p = cfg.loc then base Λ ^ (2 * max (cfg.val 0) (cfg.val 1) + 2)
      else base Λ ^ (2 * max (cfg.val 0) (cfg.val 1))

/-- One-step algebraic relation between `P.Φ` and `P.maxPlusMap.liftStep` when `Z_hom = b · U_hom`
and all machine coordinates agree up to a common factor `k`. -/
theorem Φ_eq_mul_liftStep {P : Prog Λ} (hNF : P.NF)
    {xh : HomVar Λ → ℕ} {xl : Option (Var Λ) → ℕ} {k : ℕ}
    (hZ : xh .Z = xl none * xh .U)
    (hcoord : ∀ v : Var Λ, xh v.toHom = k * xl (some v)) :
    P.Φ xh .Z = xl none * P.Φ xh .U ∧
      ∀ v : Var Λ, P.Φ xh v.toHom = (xh .U * k) ^ 3 * P.maxPlusMap.liftStep xl (some v) := by
  constructor
  · simp only [Φ, hZ]; ring
  · intro v
    cases v with
    | Z =>
      simp only [Var.toHom, Φ, MZ, Map.liftStep, maxPlusMap, Finset.mul_sum]
      rw [Finset.sum_image (fun q₁ _ q₂ _ h => P.termZ_inj h)]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold wZ termZ constZ paceConst
      rw [evalLift_triple]
      have hZq := hcoord .Z
      have hTq := hcoord (.T q)
      simp only [Var.toHom] at hZq hTq
      cases (P.instr q).holdsZ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have hZ2 : xh .Z ^ 2 = (xl none * xh .U) ^ 2 := by rw [hZ]
        rw [hZ2, hZq, hTq]; ring
      · rw [hZq, hTq]; ring
    | C r =>
      simp only [Var.toHom, Φ, MC, Map.liftStep, maxPlusMap, Finset.mul_sum]
      rw [Finset.sum_image (fun q₁ _ q₂ _ h => P.termC_inj r h)]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold wC termC constC paceConst
      rw [evalLift_triple]
      have hCq := hcoord (.C r)
      have hTq := hcoord (.T q)
      simp only [Var.toHom] at hCq hTq
      cases (P.instr q).holdsC r <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [hCq, hTq, hZ]; ring
      · rw [hCq, hTq]; ring
    | T p =>
      simp only [Var.toHom, Φ, Map.liftStep, maxPlusMap, Finset.mul_sum]
      rw [sum_filterMap]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hZq := hcoord .Z
      have hTq := hcoord (.T q)
      simp only [Var.toHom] at hZq hTq
      have hZ3 : xh .Z ^ 3 = (xl none * xh .U) ^ 3 := by rw [hZ]
      have hZ2 : xh .Z ^ 2 = (xl none * xh .U) ^ 2 := by rw [hZ]
      cases hq : P.instr q with
      | add _ _ | sub _ _ | nop _ =>
        simp only [contrib, incomingTerm, hq]
        split_ifs
        · dsimp only
          rw [evalLift_triple]
          calc xh .Z ^ 4 * xh (.T q) ^ 2
              = xh .Z ^ 3 * xh .Z * xh (.T q) ^ 2 := by ring
            _ = (xl none * xh .U) ^ 3 * (k * xl (some .Z)) * (k * xl (some (.T q))) ^ 2 := by
                rw [hZ3, hZq, hTq]
            _ = (xh .U * k) ^ 3 *
                (xl none ^ 3 * (xl (some .Z) * xl (some (.T q)) * xl (some (.T q)))) := by ring
        · simp
      | test r q0 q1 =>
        have hne : q0 ≠ q1 := (hNF q r q0 q1 hq).1
        have hCq := hcoord (.C r)
        simp only [Var.toHom] at hCq
        simp only [contrib, incomingTerm, hq]
        by_cases h0 : q0 = p
        · have h1 : q1 ≠ p := fun e => hne (h0.trans e.symm)
          simp only [h0, h1, ↓reduceIte, add_zero]
          rw [evalLift_triple, hZ, hCq, hTq]
          ring
        · by_cases h1 : q1 = p
          · simp only [h0, h1, ↓reduceIte, zero_add]
            rw [evalLift_triple]
            calc xh .U * xh .Z ^ 3 * xh (.T q) ^ 2
                = xh .U * xh .Z ^ 2 * xh .Z * xh (.T q) ^ 2 := by ring
              _ = xh .U * (xl none * xh .U) ^ 2 * (k * xl (some .Z)) *
                  (k * xl (some (.T q))) ^ 2 := by
                  rw [hZ2, hZq, hTq]
              _ = (xh .U * k) ^ 3 *
                  (xl none ^ 2 * (xl (some .Z) * xl (some (.T q)) * xl (some (.T q)))) := by ring
          · simp [h0, h1]

/-- **Homogeneous orbit bridge:** at every step `n`, the homogeneous orbit of `P.H`
from `homStartNat cfg` agrees with the lifted orbit of `P.maxPlusMap.lift` from `startNat cfg` on
all machine coordinates up to a common positive factor `k`, and satisfies `Z = b · U`. -/
theorem hom_orbit_bridge {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      P.H^[n] (homStartNat cfg) .Z =
        (P.maxPlusMap.lift)^[n] (startNat cfg) none * P.H^[n] (homStartNat cfg) .U ∧
      ∀ v : Var Λ,
        P.H^[n] (homStartNat cfg) v.toHom =
          k * (P.maxPlusMap.lift)^[n] (startNat cfg) (some v) := by
  induction n with
  | zero =>
    refine ⟨1, Nat.one_pos, ?_, fun v => by cases v <;> simp [homStartNat, startNat, Var.toHom]⟩
    simp only [Function.iterate_zero, id_eq, homStartNat, startNat, pow_succ]
    ring
  | succ n ih =>
    obtain ⟨k, hk, hZ, hcoord⟩ := ih
    have hZlen : 0 < (P.maxPlusMap.lift)^[n] (startNat cfg) (some .Z) :=
      Z_pos hNF cfg hsafe n
    have hZhom : 0 < P.H^[n] (homStartNat cfg) .Z := by
      have := hcoord .Z
      simp only [Var.toHom] at this
      rw [this]
      exact Nat.mul_pos hk hZlen
    have hUpos : 0 < P.H^[n] (homStartNat cfg) .U := by
      by_contra h0
      have h0' : P.H^[n] (homStartNat cfg) .U = 0 := by omega
      rw [h0', mul_zero] at hZ
      omega
    obtain ⟨hΦZ, hΦv⟩ := Φ_eq_mul_liftStep hNF hZ hcoord
    refine ⟨(P.H^[n] (homStartNat cfg) .U * k) ^ 6, by positivity, ?_, fun v => ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change P.Φ _ .Z ^ 2 = ((P.maxPlusMap.lift)^[n] (startNat cfg) none) ^ 2 * P.Φ _ .U ^ 2
      rw [hΦZ, mul_pow]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change P.Φ _ v.toHom ^ 2 = _ * P.maxPlusMap.liftStep _ (some v) ^ 2
      rw [hΦv v, mul_pow, ← pow_mul]

theorem hom_Z_pos {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) :
    0 < P.H^[n] (homStartNat cfg) .Z := by
  obtain ⟨k, hk, _, hcoord⟩ := hom_orbit_bridge hNF cfg hsafe n
  have hZ := hcoord .Z
  simp only [Var.toHom] at hZ
  rw [hZ]
  exact Nat.mul_pos hk (Z_pos hNF cfg hsafe n)

/-- Program simulation for the homogeneous map `P.H`. -/
theorem hom_loc_eq_iff {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) {p : Λ} (hp : ¬ P.IsTestTarget p) :
    (P.run cfg n).loc = p ↔
      P.H^[n] (homStartNat cfg) .Z < P.H^[n] (homStartNat cfg) (.T p) := by
  obtain ⟨k, hk, _, hcoord⟩ := hom_orbit_bridge hNF cfg hsafe n
  have hZ := hcoord .Z
  have hT := hcoord (.T p)
  simp only [Var.toHom] at hZ hT
  rw [hZ, hT, mul_lt_mul_iff_right₀ hk]
  exact loc_eq_iff hNF cfg hsafe n hp

/-- Along the homogeneous orbit, `Z(n) ≠ T_p(n)` for every non-test-target `p`. -/
theorem hom_Z_ne_T {P : Prog Λ} (hNF : P.NF) (cfg : Config Λ)
    (hsafe : ∀ n r next, P.instr (P.run cfg n).loc = .sub r next → 1 ≤ (P.run cfg n).val r)
    (n : ℕ) {p : Λ} (hp : ¬ P.IsTestTarget p) :
    P.H^[n] (homStartNat cfg) .Z ≠ P.H^[n] (homStartNat cfg) (.T p) := by
  obtain ⟨k, hk, _, hcoord⟩ := hom_orbit_bridge hNF cfg hsafe n
  have hZ := hcoord .Z
  have hT := hcoord (.T p)
  simp only [Var.toHom] at hZ hT
  rw [hZ, hT, ne_eq, mul_right_inj' hk.ne']
  exact Z_ne_T hNF cfg hsafe n hp

end Prog

/-! ## Machine-level simulation for the homogeneous map -/

namespace Machine

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The homogeneous degree-12 polynomial map of a two-counter machine `M`. -/
noncomputable def homPoly (M : Machine Q) (v : HomVar (Loc Q)) :
    MvPolynomial (HomVar (Loc Q)) ℤ :=
  M.compile.homPoly v

theorem homPoly_isHomogeneous (M : Machine Q) (v : HomVar (Loc Q)) :
    (M.homPoly v).IsHomogeneous 12 :=
  M.compile.homPoly_isHomogeneous v

theorem homPoly_coeff_mem (M : Machine Q) (v : HomVar (Loc Q)) (d : HomVar (Loc Q) →₀ ℕ) :
    (M.homPoly v).coeff d ∈ ({0, 1, 2} : Set ℤ) :=
  M.compile.homPoly_coeff_mem M.compile_NF v d

/-- The positive integer start point for `M.homPoly` from configuration `c`. -/
def homStart (c : Config Q) (v : HomVar (Loc Q)) : ℤ :=
  (Prog.homStartNat (embed c) v : ℕ)

/-- The orbit of `Machine.homStart c` under `M.homPoly`. -/
noncomputable def homOrbit (M : Machine Q) (c : Config Q) (n : ℕ) : HomVar (Loc Q) → ℤ :=
  polyOrbit M.homPoly (homStart c) n

theorem homOrbit_eq (M : Machine Q) (c : Config Q) (n : ℕ) (v : HomVar (Loc Q)) :
    M.homOrbit c n v = ((M.compile.H^[n] (Prog.homStartNat (embed c)) v : ℕ) : ℤ) :=
  Prog.polyOrbit_homPoly_natCast M.compile (Prog.homStartNat (embed c)) n v

theorem hom_compile_loc_eq_iff (M : Machine Q) (c : Config Q) (n : ℕ) (q : Q) :
    (M.compile.run (embed c) n).loc = .main q ↔
      M.homOrbit c n .Z < M.homOrbit c n (.T (.main q)) := by
  rw [homOrbit_eq, homOrbit_eq, Nat.cast_lt]
  exact Prog.hom_loc_eq_iff M.compile_NF (embed c) (fun n _ _ h => M.safe c n h) n
    (M.not_isTestTarget_main q)

theorem homOrbit_ne (M : Machine Q) (c : Config Q) (n : ℕ) (q : Q) :
    M.homOrbit c n .Z ≠ M.homOrbit c n (.T (.main q)) := by
  rw [homOrbit_eq, homOrbit_eq, Ne, Nat.cast_inj]
  exact Prog.hom_Z_ne_T M.compile_NF (embed c) (fun n _ _ h => M.safe c n h) n
    (M.not_isTestTarget_main q)

theorem hom_reaches_iff (M : Machine Q) (c : Config Q) (q : Q) :
    (∃ n, (M.run c n).loc = q) ↔ ∃ n, M.homOrbit c n .Z < M.homOrbit c n (.T (.main q)) := by
  rw [← M.reaches_main_iff c q]
  exact exists_congr fun n => M.hom_compile_loc_eq_iff c n q

/-- Halting equivalence for the homogeneous degree-12 map. -/
theorem hom_halts_iff (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔ ∃ n, M.homOrbit c n .Z < M.homOrbit c n (.T (.main h)) := by
  rw [← M.hom_reaches_iff c h]
  exact exists_congr fun n => hh _

/-- Strict positivity equivalence for the homogeneous degree-12 map. -/
theorem hom_not_halts_iff_forall_pos (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    ¬ M.Halts c ↔ ∀ n, 0 < M.homOrbit c n .Z - M.homOrbit c n (.T (.main h)) := by
  rw [M.hom_halts_iff c hh, not_exists]
  refine forall_congr' fun n => ?_
  have hne := M.homOrbit_ne c n h
  constructor
  · intro hn
    have : M.homOrbit c n (.T (.main h)) < M.homOrbit c n .Z :=
      lt_of_le_of_ne (not_lt.mp hn) hne.symm
    linarith
  · intro hn
    linarith

/-- Nonnegative positivity equivalence for the homogeneous degree-12 map. -/
theorem hom_not_halts_iff_forall_nonneg (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    ¬ M.Halts c ↔ ∀ n, 0 ≤ M.homOrbit c n .Z - M.homOrbit c n (.T (.main h)) := by
  rw [M.hom_halts_iff c hh, not_exists]
  refine forall_congr' fun n => ?_
  constructor
  · intro hn
    linarith [not_lt.mp hn]
  · intro hn
    linarith

/-- Eventual halting equivalence for the homogeneous degree-12 map. -/
theorem hom_halts_iff_eventually (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔ ∃ N, ∀ n, N ≤ n → M.homOrbit c n .Z < M.homOrbit c n (.T (.main h)) := by
  constructor
  · intro hH
    obtain ⟨n, hn⟩ : ∃ n, (M.run c n).loc = h := by
      obtain ⟨n, hn⟩ := hH
      exact ⟨n, (hh _).mp hn⟩
    obtain ⟨k, hk⟩ := (M.reaches_main_iff c h).mpr ⟨n, hn⟩
    refine ⟨k, fun n hkn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact (M.hom_compile_loc_eq_iff c (k + j) h).mp
      (M.compile_run_halt c ((hh h).mpr rfl) hk j)
  · rintro ⟨N, hN⟩
    exact (M.hom_halts_iff c hh).mpr ⟨N, hN N le_rfl⟩

/-- Nonnegative eventual halting equivalence for the homogeneous degree-12 map. -/
theorem hom_halts_iff_eventually_le (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔ ∃ N, ∀ n, N ≤ n → M.homOrbit c n .Z ≤ M.homOrbit c n (.T (.main h)) := by
  rw [M.hom_halts_iff_eventually c hh]
  refine exists_congr fun N => forall₂_congr fun n _ => ?_
  exact (le_iff_lt_or_eq.trans (or_iff_left (M.homOrbit_ne c n h))).symm

end Machine

end PolynomialPositivity
