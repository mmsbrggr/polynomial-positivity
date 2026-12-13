module

public import PolynomialPositivity.Homogeneous
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Homogeneous degree-2 polynomial maps

This file formalizes the "Degree two" variant of the paper:

* A 4-stage cyclic pipeline `(Y₀, Y₁, Y₂, Y₃) ↦ (Q₄(Y₃), Q₁(Y₀), Q₂(Y₁), Q₃(Y₂))` started at
  `(X, Q₁(X), Q₂(Q₁(X)), Q₃(Q₂(Q₁(X))))` shows `X` once and then every later point of the orbit of
  `Q₄ ∘ Q₃ ∘ Q₂ ∘ Q₁` four times (`pipeStep4_iterate_fst`).
* Scaling the homogeneous degree-12 map `H` by `Z⁴` gives `H16(X) = Z⁴ · H(X) = (Z² · Φ(X))²`,
  which agrees with `H` up to positive scalar factors along orbits where `Z > 0`, and factors into
  four homogeneous quadratic maps `Q₁, Q₂, Q₃, Q₄` with coefficients in `{0, 1}`
  (`Prog.quadPoly_isHomogeneous`, `Prog.quadPoly_coeff_mem`).
* Adding a difference coordinate `G_v - G_u` between distinct stage-0 coordinates keeps all
  coefficients in `{-1, 0, 1}` (`Prog.diffMap_quadPoly_coeff_mem_of_ne`,
  `Prog.diffMap_quadPoly_coeff_mem`).
-/

@[expose] public section

namespace PolynomialPositivity

/-! ## General 4-stage cyclic pipeline -/

/-- One step of the 4-stage cyclic pipeline `(y₀, y₁, y₂, y₃) ↦ (f₄ y₃, f₁ y₀, f₂ y₁, f₃ y₂)`. -/
def pipeStep4 {A₀ A₁ A₂ A₃ : Type} (f₁ : A₀ → A₁) (f₂ : A₁ → A₂) (f₃ : A₂ → A₃) (f₄ : A₃ → A₀) :
    A₀ × A₁ × A₂ × A₃ → A₀ × A₁ × A₂ × A₃
  | (y₀, y₁, y₂, y₃) => (f₄ y₃, f₁ y₀, f₂ y₁, f₃ y₂)

/-- Pre-filled initial state `(x, f₁ x, f₂ (f₁ x), f₃ (f₂ (f₁ x)))` of the 4-stage pipeline. -/
def pipeInit4 {A₀ A₁ A₂ A₃ : Type} (f₁ : A₀ → A₁) (f₂ : A₁ → A₂) (f₃ : A₂ → A₃) (x : A₀) :
    A₀ × A₁ × A₂ × A₃ :=
  (x, f₁ x, f₂ (f₁ x), f₃ (f₂ (f₁ x)))

/-- Explicit state of the pre-filled 4-stage pipeline at step `t`. -/
def pipeState4 {A₀ A₁ A₂ A₃ : Type} (f₁ : A₀ → A₁) (f₂ : A₁ → A₂) (f₃ : A₂ → A₃) (f₄ : A₃ → A₀)
    (x : A₀) (t : ℕ) : A₀ × A₁ × A₂ × A₃ :=
  let g := fun y => f₄ (f₃ (f₂ (f₁ y)))
  let m := t / 4
  match t % 4 with
  | 0 => (g^[m] x, f₁ (g^[m] x), f₂ (f₁ (g^[m] x)), f₃ (f₂ (f₁ (g^[m] x))))
  | 1 => (g^[m + 1] x, f₁ (g^[m] x), f₂ (f₁ (g^[m] x)), f₃ (f₂ (f₁ (g^[m] x))))
  | 2 => (g^[m + 1] x, f₁ (g^[m + 1] x), f₂ (f₁ (g^[m] x)), f₃ (f₂ (f₁ (g^[m] x))))
  | _ => (g^[m + 1] x, f₁ (g^[m + 1] x), f₂ (f₁ (g^[m + 1] x)), f₃ (f₂ (f₁ (g^[m] x))))

theorem pipeStep4_iterate {A₀ A₁ A₂ A₃ : Type}
    (f₁ : A₀ → A₁) (f₂ : A₁ → A₂) (f₃ : A₂ → A₃) (f₄ : A₃ → A₀) (x : A₀) (t : ℕ) :
    (pipeStep4 f₁ f₂ f₃ f₄)^[t] (pipeInit4 f₁ f₂ f₃ x) = pipeState4 f₁ f₂ f₃ f₄ x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    set g := fun y => f₄ (f₃ (f₂ (f₁ y)))
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with hr | hr | hr | hr
    · have h1 : (t + 1) % 4 = 1 := by omega
      have h2 : (t + 1) / 4 = t / 4 := by omega
      simp only [pipeState4, pipeStep4, hr, h1, h2]
      exact congrArg (fun a => (a, f₁ (g^[t / 4] x), f₂ (f₁ (g^[t / 4] x)),
        f₃ (f₂ (f₁ (g^[t / 4] x))))) (Function.iterate_succ_apply' g (t / 4) x).symm
    · have h1 : (t + 1) % 4 = 2 := by omega
      have h2 : (t + 1) / 4 = t / 4 := by omega
      simp only [pipeState4, pipeStep4, hr, h1, h2]
      exact congrArg (fun a => (a, f₁ (g^[t / 4 + 1] x), f₂ (f₁ (g^[t / 4] x)),
        f₃ (f₂ (f₁ (g^[t / 4] x))))) (Function.iterate_succ_apply' g (t / 4) x).symm
    · have h1 : (t + 1) % 4 = 3 := by omega
      have h2 : (t + 1) / 4 = t / 4 := by omega
      simp only [pipeState4, pipeStep4, hr, h1, h2]
      exact congrArg (fun a => (a, f₁ (g^[t / 4 + 1] x), f₂ (f₁ (g^[t / 4 + 1] x)),
        f₃ (f₂ (f₁ (g^[t / 4] x))))) (Function.iterate_succ_apply' g (t / 4) x).symm
    · have h1 : (t + 1) % 4 = 0 := by omega
      have h2 : (t + 1) / 4 = t / 4 + 1 := by omega
      simp only [pipeState4, pipeStep4, hr, h1, h2]
      exact congrArg (fun a => (a, f₁ (g^[t / 4 + 1] x), f₂ (f₁ (g^[t / 4 + 1] x)),
        f₃ (f₂ (f₁ (g^[t / 4 + 1] x))))) (Function.iterate_succ_apply' g (t / 4) x).symm

/-- At every step `t ≥ 0`, the first block of the 4-stage pipeline holds `g^((t + 3) / 4)(x)`. -/
theorem pipeStep4_iterate_fst {A₀ A₁ A₂ A₃ : Type}
    (f₁ : A₀ → A₁) (f₂ : A₁ → A₂) (f₃ : A₂ → A₃) (f₄ : A₃ → A₀) (x : A₀) (t : ℕ) :
    ((pipeStep4 f₁ f₂ f₃ f₄)^[t] (pipeInit4 f₁ f₂ f₃ x)).1 =
      (fun y => f₄ (f₃ (f₂ (f₁ y))))^[(t + 3) / 4] x := by
  rw [pipeStep4_iterate]
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hr | hr
  · have hq : (t + 3) / 4 = t / 4 := by omega
    simp [pipeState4, hr, hq]
  · have hq : (t + 3) / 4 = t / 4 + 1 := by omega
    rcases hr with hr | hr | hr <;> simp [pipeState4, hr, hq]

/-! ## Scaling `Prog.H` to degree 16 (`Z⁴ · H`) -/

namespace Prog

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- Homogeneous degree-16 scaling `H16(X) = (Z² · Φ(X))² = Z⁴ · H(X)`. -/
def H16 {R : Type} [CommSemiring R] (P : Prog Λ) (x : HomVar Λ → R) (v : HomVar Λ) : R :=
  (x .Z ^ 2 * P.Φ x v) ^ 2

theorem Φ_smul {R : Type} [CommSemiring R] (P : Prog Λ) (c : R) (x : HomVar Λ → R)
    (v : HomVar Λ) : P.Φ (fun w => c * x w) v = c ^ 6 * P.Φ x v := by
  have hMZ : P.MZ (fun w => c * x w) = c ^ 4 * P.MZ x := by
    simp only [MZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold wZ; split_ifs <;> ring
  have hMC : ∀ r, P.MC (fun w => c * x w) r = c ^ 4 * P.MC x r := by
    intro r
    simp only [MC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold wC; split_ifs <;> ring
  cases v with
  | Z => simp only [Φ, hMZ]; ring
  | U => simp only [Φ, hMZ]; ring
  | C r => simp only [Φ, hMC]; ring
  | T p =>
    simp only [Φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold contrib
    cases P.instr q <;> · dsimp only; split_ifs <;> ring

theorem H16_orbit_eq_mul_H (P : Prog Λ) (x0 : HomVar Λ → ℕ)
    (hZ : ∀ k, 0 < P.H^[k] x0 .Z) (n : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ v : HomVar Λ, P.H16^[n] x0 v = c * P.H^[n] x0 v := by
  induction n with
  | zero => exact ⟨1, Nat.one_pos, fun v => by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hcoord⟩ := ih
    refine ⟨(c ^ 8 * P.H^[n] x0 .Z ^ 2) ^ 2, by have := hZ n; positivity, fun v => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : P.H16^[n] x0 = fun w => c * P.H^[n] x0 w := funext hcoord
    rw [hfun]
    change ((c * P.H^[n] x0 .Z) ^ 2 * P.Φ (fun w => c * P.H^[n] x0 w) v) ^ 2 =
      (c ^ 8 * P.H^[n] x0 .Z ^ 2) ^ 2 * P.Φ (P.H^[n] x0) v ^ 2
    rw [P.Φ_smul c (P.H^[n] x0) v]
    ring

end Prog

/-! ## Four homogeneous degree-2 layers for `Z⁴ · H` -/

/-- Stage-1 variables (products of two variables from `HomVar Λ`). -/
inductive Q1Var (Λ : Type) where
  /-- `Z²` -/
  | ZZ
  /-- `U²` -/
  | UU
  /-- `Z · U` -/
  | ZU
  /-- `U · C_r` -/
  | UC (r : Fin 2)
  /-- `Z · C_r` -/
  | ZC (r : Fin 2)
  /-- `T_q²` -/
  | TT (q : Λ)
  deriving DecidableEq, Fintype

/-- Stage-2 variables (degree-4 sums and powers). -/
inductive Q2Var (Λ : Type) where
  /-- `Z⁴` -/
  | Z4
  /-- `Z³ · U` -/
  | Z3U
  /-- `Z² · U²` -/
  | Z2U2
  /-- `Z² · U · C_r` -/
  | Z2UC (r : Fin 2)
  /-- ruler sum `MZ` -/
  | MZ
  /-- counter sum `MC r` -/
  | MC (r : Fin 2)
  /-- incoming location sum `A_p` (so `Z⁴ · A_p = Z² · Φ_{T_p}`) -/
  | A (p : Λ)
  deriving DecidableEq, Fintype

/-- Combined variables of the 4-stage homogeneous degree-2 pipeline. -/
inductive QuadVar (Λ : Type) where
  /-- Stage 0: main state `HomVar Λ` -/
  | s0 (v : HomVar Λ)
  /-- Stage 1: quadratic monomials `Q1Var Λ` -/
  | s1 (v : Q1Var Λ)
  /-- Stage 2: degree-4 sums and powers `Q2Var Λ` -/
  | s2 (v : Q2Var Λ)
  /-- Stage 3: degree-8 pre-squaring state `Z² · Φ` -/
  | s3 (v : HomVar Λ)
  deriving DecidableEq, Fintype

namespace Prog

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- Layer 1 (`HomVar Λ → Q1Var Λ`): products of two variables. -/
def Q1 {R : Type} [CommSemiring R] (x : HomVar Λ → R) : Q1Var Λ → R
  | .ZZ => x .Z * x .Z
  | .UU => x .U * x .U
  | .ZU => x .Z * x .U
  | .UC r => x .U * x (.C r)
  | .ZC r => x .Z * x (.C r)
  | .TT q => x (.T q) * x (.T q)

/-- Contribution of source location `q` to `A_p` in Layer 2. -/
def contribQ2 {R : Type} [CommSemiring R] (P : Prog Λ) (y : Q1Var Λ → R) (q p : Λ) : R :=
  match P.instr q with
  | .add _ next | .sub _ next | .nop next => if next = p then y .ZZ * y (.TT q) else 0
  | .test r q0 q1 =>
      (if q0 = p then y (.ZC r) * y (.TT q) else 0) +
        (if q1 = p then y .ZU * y (.TT q) else 0)

/-- Layer 2 (`Q1Var Λ → Q2Var Λ`): sums of products. -/
def Q2 {R : Type} [CommSemiring R] (P : Prog Λ) (y : Q1Var Λ → R) : Q2Var Λ → R
  | .Z4 => y .ZZ * y .ZZ
  | .Z3U => y .ZZ * y .ZU
  | .Z2U2 => y .ZU * y .ZU
  | .Z2UC r => y .ZZ * y (.UC r)
  | .MZ => ∑ q, (if (P.instr q).holdsZ then y .UU else y .ZZ) * y (.TT q)
  | .MC r => ∑ q, (if (P.instr q).holdsC r then y .UU else y .ZZ) * y (.TT q)
  | .A p => ∑ q, P.contribQ2 y q p

/-- Layer 3 (`Q2Var Λ → HomVar Λ`): products. -/
def Q3 {R : Type} [CommSemiring R] (y : Q2Var Λ → R) : HomVar Λ → R
  | .Z => y .Z3U * y .MZ
  | .U => y .Z2U2 * y .MZ
  | .C r => y (.Z2UC r) * y (.MC r)
  | .T p => y .Z4 * y (.A p)

/-- Layer 4 (`HomVar Λ → HomVar Λ`): coordinatewise squares. -/
def Q4 {R : Type} [CommSemiring R] (y : HomVar Λ → R) (v : HomVar Λ) : R :=
  y v * y v

theorem Q3_Q2_Q1_eq {R : Type} [CommSemiring R] (P : Prog Λ) (x : HomVar Λ → R) (v : HomVar Λ) :
    Q3 (P.Q2 (Q1 x)) v = x .Z ^ 2 * P.Φ x v := by
  have hMZ : P.Q2 (Q1 x) .MZ = P.MZ x := by
    simp only [Q2, Q1, MZ]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold wZ; split_ifs <;> ring
  have hMC : ∀ r, P.Q2 (Q1 x) (.MC r) = P.MC x r := by
    intro r
    simp only [Q2, Q1, MC]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold wC; split_ifs <;> ring
  cases v with
  | Z => simp only [Q3, Φ]; rw [hMZ]; simp only [Q2, Q1]; ring
  | U => simp only [Q3, Φ]; rw [hMZ]; simp only [Q2, Q1]; ring
  | C r => simp only [Q3, Φ]; rw [hMC]; simp only [Q2, Q1]; ring
  | T p =>
    simp only [Q3, Φ, Q2, Q1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold contribQ2 contrib
    cases P.instr q <;> · dsimp only; simp only [Q1]; split_ifs <;> ring

theorem Q4_Q3_Q2_Q1_eq {R : Type} [CommSemiring R] (P : Prog Λ) (x : HomVar Λ → R)
    (v : HomVar Λ) : Q4 (Q3 (P.Q2 (Q1 x))) v = P.H16 x v := by
  simp only [Q4, Q3_Q2_Q1_eq, H16, sq]

/-- The combined homogeneous degree-2 pipeline map on `QuadVar Λ`. -/
def quadStep {R : Type} [CommSemiring R] (P : Prog Λ) (y : QuadVar Λ → R) : QuadVar Λ → R
  | .s0 v => Q4 (fun u => y (.s3 u)) v
  | .s1 v => Q1 (fun u => y (.s0 u)) v
  | .s2 v => P.Q2 (fun u => y (.s1 u)) v
  | .s3 v => Q3 (fun u => y (.s2 u)) v

/-- Pre-filled start vector of `P.quadStep` from a `HomVar Λ` start vector `x0`. -/
def quadStartOf {R : Type} [CommSemiring R] (P : Prog Λ) (x0 : HomVar Λ → R) : QuadVar Λ → R
  | .s0 v => x0 v
  | .s1 v => Q1 x0 v
  | .s2 v => P.Q2 (Q1 x0) v
  | .s3 v => Q3 (P.Q2 (Q1 x0)) v

omit [Fintype Λ] [DecidableEq Λ] in
theorem map_Q1 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (x : HomVar Λ → R)
    (v : Q1Var Λ) : f (Q1 x v) = Q1 (fun w => f (x w)) v := by
  cases v <;> simp [Q1]

theorem map_Q2 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : Prog Λ)
    (y : Q1Var Λ → R) (v : Q2Var Λ) : f (P.Q2 y v) = P.Q2 (fun w => f (y w)) v := by
  cases v with
  | Z4 | Z3U | Z2U2 | Z2UC _ => simp [Q2]
  | MZ | MC _ => simp [Q2, apply_ite f]
  | A p =>
    simp only [Q2, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold contribQ2
    cases P.instr q <;> simp [apply_ite f]

omit [Fintype Λ] [DecidableEq Λ] in
theorem map_Q3 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (y : Q2Var Λ → R)
    (v : HomVar Λ) : f (Q3 y v) = Q3 (fun w => f (y w)) v := by
  cases v <;> simp [Q3]

theorem map_quadStep {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : Prog Λ)
    (y : QuadVar Λ → R) (w : QuadVar Λ) :
    f (P.quadStep y w) = P.quadStep (fun u => f (y u)) w := by
  cases w with
  | s0 v => simp [quadStep, Q4]
  | s1 v => simp only [quadStep]; exact map_Q1 f _ v
  | s2 v => simp only [quadStep]; exact map_Q2 f P _ v
  | s3 v => simp only [quadStep]; exact map_Q3 f _ v

/-- Pack a `QuadVar Λ → R` vector into a 4-tuple of stage vectors. -/
def packQ {R : Type} (y : QuadVar Λ → R) :
    (HomVar Λ → R) × (Q1Var Λ → R) × (Q2Var Λ → R) × (HomVar Λ → R) :=
  (fun v => y (.s0 v), fun v => y (.s1 v), fun v => y (.s2 v), fun v => y (.s3 v))

theorem packQ_quadStep {R : Type} [CommSemiring R] (P : Prog Λ) (y : QuadVar Λ → R) :
    packQ (P.quadStep y) = pipeStep4 Q1 P.Q2 Q3 Q4 (packQ y) := rfl

theorem packQ_iterate {R : Type} [CommSemiring R] (P : Prog Λ) (y : QuadVar Λ → R) (t : ℕ) :
    packQ (P.quadStep^[t] y) = (pipeStep4 Q1 P.Q2 Q3 Q4)^[t] (packQ y) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', packQ_quadStep, ih]

/-- At every step `t ≥ 0`, the stage-0 block of `P.quadStep` holds `P.H16^((t + 3) / 4)(x0)`. -/
theorem quadStep_iterate_s0 {R : Type} [CommSemiring R] (P : Prog Λ) (x0 : HomVar Λ → R) (t : ℕ)
    (v : HomVar Λ) :
    P.quadStep^[t] (P.quadStartOf x0) (.s0 v) = P.H16^[(t + 3) / 4] x0 v := by
  have h1 : (packQ (P.quadStep^[t] (P.quadStartOf x0))).1 v =
      P.quadStep^[t] (P.quadStartOf x0) (.s0 v) := rfl
  rw [← h1, packQ_iterate]
  change ((pipeStep4 (Q1 (R := R)) (P.Q2 (R := R)) (Q3 (R := R)) (Q4 (R := R)))^[t]
    (pipeInit4 (Q1 (R := R)) (P.Q2 (R := R)) (Q3 (R := R)) x0)).1 v = _
  rw [pipeStep4_iterate_fst]
  have hg : (fun y : HomVar Λ → R => Q4 (Q3 (P.Q2 (Q1 y)))) = P.H16 :=
    funext fun y => funext fun u => Q4_Q3_Q2_Q1_eq P y u
  rw [hg]

/-- The homogeneous degree-2 polynomial map `P.quadPoly : QuadVar Λ → MvPolynomial (QuadVar Λ) ℤ`.
-/
noncomputable def quadPoly (P : Prog Λ) (w : QuadVar Λ) : MvPolynomial (QuadVar Λ) ℤ :=
  P.quadStep (fun u => MvPolynomial.X u) w

theorem eval_quadPoly (P : Prog Λ) (y : QuadVar Λ → ℤ) (w : QuadVar Λ) :
    MvPolynomial.eval y (P.quadPoly w) = P.quadStep y w := by
  simp [quadPoly, map_quadStep]

theorem polyOrbit_quadPoly_natCast (P : Prog Λ) (y : QuadVar Λ → ℕ) (t : ℕ) (w : QuadVar Λ) :
    polyOrbit P.quadPoly (fun u => (y u : ℤ)) t w = ((P.quadStep^[t] y w : ℕ) : ℤ) := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    have h : polyOrbit P.quadPoly (fun u => (y u : ℤ)) t =
        fun u => ((P.quadStep^[t] y u : ℕ) : ℤ) := funext ih
    rw [polyOrbit_succ, eval_quadPoly, h, Function.iterate_succ_apply']
    exact (P.map_quadStep (Nat.castRingHom ℤ) _ w).symm

/-- Every coordinate of `P.quadPoly` is homogeneous of degree `2`. -/
theorem quadPoly_isHomogeneous (P : Prog Λ) (w : QuadVar Λ) : (P.quadPoly w).IsHomogeneous 2 := by
  open MvPolynomial in
  have hmul : ∀ u v : QuadVar Λ,
      ((X u : MvPolynomial (QuadVar Λ) ℤ) * X v).IsHomogeneous 2 :=
    fun u v => (isHomogeneous_X ℤ u).mul (isHomogeneous_X ℤ v)
  have hite : ∀ (c : Prop) [Decidable c] {φ : MvPolynomial (QuadVar Λ) ℤ},
      φ.IsHomogeneous 2 → (if c then φ else 0).IsHomogeneous 2 := by
    intro c _ φ h; split <;> [exact h; exact isHomogeneous_zero _ _ _]
  cases w with
  | s0 v => exact hmul _ _
  | s1 v => cases v <;> exact hmul _ _
  | s2 v =>
    cases v with
    | Z4 | Z3U | Z2U2 | Z2UC _ => exact hmul _ _
    | MZ =>
      refine IsHomogeneous.sum _ _ _ fun q _ => ?_
      dsimp only
      split_ifs <;> exact hmul _ _
    | MC r =>
      refine IsHomogeneous.sum _ _ _ fun q _ => ?_
      dsimp only
      split_ifs <;> exact hmul _ _
    | A p =>
      refine IsHomogeneous.sum _ _ _ fun q _ => ?_
      change (P.contribQ2 (fun u => (X (.s1 u) : MvPolynomial (QuadVar Λ) ℤ)) q p).IsHomogeneous 2
      unfold contribQ2
      cases P.instr q with
      | add _ _ | sub _ _ | nop _ => exact hite _ (hmul _ _)
      | test _ _ _ => exact (hite _ (hmul _ _)).add (hite _ (hmul _ _))
  | s3 v => cases v <;> exact hmul _ _

omit [Fintype Λ] [DecidableEq Λ] in
private theorem coeff_mul_X_mem {σ : Type} (u v : σ) (d : σ →₀ ℕ) :
    ((MvPolynomial.X u : MvPolynomial σ ℤ) * MvPolynomial.X v).coeff d ∈ ({0, 1} : Set ℤ) := by
  classical
  have h : (MvPolynomial.X u : MvPolynomial σ ℤ) * MvPolynomial.X v =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    change MvPolynomial.monomial (Finsupp.single u 1) 1 *
        MvPolynomial.monomial (Finsupp.single v 1) 1 = _
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [h, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

omit [Fintype Λ] in
private theorem sum_tagged_coeff_mem (S : Finset Λ) (e : Λ → QuadVar Λ →₀ ℕ)
    (he : ∀ q ∈ S, ∀ p, e q (.s1 (.TT p)) = if p = q then 1 else 0) (d : QuadVar Λ →₀ ℕ) :
    (∑ q ∈ S, MvPolynomial.monomial (e q) (1 : ℤ)).coeff d ∈ ({0, 1} : Set ℤ) := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_boole]
  set A := S.filter fun q => e q = d
  have hcard : A.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
    simp only [A, Finset.mem_filter] at hq₁ hq₂
    have heq := DFunLike.congr_fun (hq₁.2.trans hq₂.2.symm) (.s1 (.TT q₁))
    rw [he q₁ hq₁.1 q₁, he q₂ hq₂.1 q₁, ite_eq_left rfl] at heq
    by_contra hne
    rw [ite_eq_right hne] at heq
    omega
  have hcases : A.card = 0 ∨ A.card = 1 := by omega
  rcases hcases with h | h <;> simp [h]

/-- Under normal form, every coefficient of `P.quadPoly` lies in `{0, 1}`. -/
theorem quadPoly_coeff_mem {P : Prog Λ} (hNF : P.NF) (w : QuadVar Λ) (d : QuadVar Λ →₀ ℕ) :
    (P.quadPoly w).coeff d ∈ ({0, 1} : Set ℤ) := by
  open MvPolynomial in
  have hmul_mon : ∀ u v : QuadVar Λ,
      (X u : MvPolynomial (QuadVar Λ) ℤ) * X v =
        monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := fun u v => by
    change monomial (Finsupp.single u 1) 1 * monomial (Finsupp.single v 1) 1 = _
    rw [monomial_mul_monomial, mul_one]
  have hTT : ∀ (u : Q1Var Λ) (_ : ∀ p, u ≠ .TT p) (q p : Λ),
      ((Finsupp.single (QuadVar.s1 u) 1 + Finsupp.single (QuadVar.s1 (.TT q)) 1 : QuadVar Λ →₀ ℕ))
        (.s1 (.TT p)) = if p = q then 1 else 0 := by
    intro u hu q p
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h0 : Finsupp.single (QuadVar.s1 u) (1 : ℕ) (.s1 (.TT p)) = 0 :=
      Finsupp.single_eq_of_ne fun h => hu p (QuadVar.s1.inj h).symm
    rw [h0, zero_add]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [ite_eq_right hpq,
        Finsupp.single_eq_of_ne fun h => hpq (Q1Var.TT.inj (QuadVar.s1.inj h))]
  cases w with
  | s0 v => exact coeff_mul_X_mem _ _ d
  | s1 v => cases v <;> exact coeff_mul_X_mem _ _ d
  | s3 v => cases v <;> exact coeff_mul_X_mem _ _ d
  | s2 v =>
    cases v with
    | Z4 | Z3U | Z2U2 | Z2UC _ => exact coeff_mul_X_mem _ _ d
    | MZ =>
      let e : Λ → QuadVar Λ →₀ ℕ := fun q =>
        Finsupp.single (.s1 (if (P.instr q).holdsZ then .UU else .ZZ)) 1 +
          Finsupp.single (.s1 (.TT q)) 1
      have hsum : P.quadPoly (.s2 .MZ) = ∑ q ∈ Finset.univ, monomial (e q) 1 := by
        simp only [quadPoly, quadStep, Q2]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases hb : (P.instr q).holdsZ <;> simp [e, hb, hmul_mon]
      rw [hsum]
      refine sum_tagged_coeff_mem Finset.univ e (fun q _ p => ?_) d
      cases hb : (P.instr q).holdsZ
      · simp only [e, hb, Bool.false_eq_true, ↓reduceIte]; exact hTT .ZZ (by simp) q p
      · simp only [e, hb, ↓reduceIte]; exact hTT .UU (by simp) q p
    | MC r =>
      let e : Λ → QuadVar Λ →₀ ℕ := fun q =>
        Finsupp.single (.s1 (if (P.instr q).holdsC r then .UU else .ZZ)) 1 +
          Finsupp.single (.s1 (.TT q)) 1
      have hsum : P.quadPoly (.s2 (.MC r)) = ∑ q ∈ Finset.univ, monomial (e q) 1 := by
        simp only [quadPoly, quadStep, Q2]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases hb : (P.instr q).holdsC r <;> simp [e, hb, hmul_mon]
      rw [hsum]
      refine sum_tagged_coeff_mem Finset.univ e (fun q _ p => ?_) d
      cases hb : (P.instr q).holdsC r
      · simp only [e, hb, Bool.false_eq_true, ↓reduceIte]; exact hTT .ZZ (by simp) q p
      · simp only [e, hb, ↓reduceIte]; exact hTT .UU (by simp) q p
    | A p =>
      let hasEdge : Λ → Bool := fun q =>
        match P.instr q with
        | .add _ next | .sub _ next | .nop next => decide (next = p)
        | .test _ q0 q1 => decide (q0 = p ∨ q1 = p)
      let e : Λ → QuadVar Λ →₀ ℕ := fun q =>
        match P.instr q with
        | .add _ _ | .sub _ _ | .nop _ =>
            Finsupp.single (.s1 .ZZ) 1 + Finsupp.single (.s1 (.TT q)) 1
        | .test r q0 _ =>
            Finsupp.single (.s1 (if q0 = p then .ZC r else .ZU)) 1 +
              Finsupp.single (.s1 (.TT q)) 1
      have hsum : P.quadPoly (.s2 (.A p)) =
          ∑ q ∈ Finset.univ.filter (fun q => hasEdge q = true), monomial (e q) 1 := by
        rw [Finset.sum_filter]
        simp only [quadPoly, quadStep, Q2]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases hq : P.instr q with
        | add _ _ | sub _ _ | nop _ =>
          simp only [contribQ2, hasEdge, e, hq, decide_eq_true_eq]
          split_ifs <;> simp [hmul_mon]
        | test r q0 q1 =>
          have hne : q0 ≠ q1 := (hNF q r q0 q1 hq).1
          simp only [contribQ2, hasEdge, e, hq, decide_eq_true_eq]
          by_cases h0 : q0 = p
          · have h1 : q1 ≠ p := fun he => hne (h0.trans he.symm)
            simp [h0, h1, hmul_mon]
          · by_cases h1 : q1 = p
            · simp [h0, h1, hmul_mon]
            · simp [h0, h1]
      rw [hsum]
      refine sum_tagged_coeff_mem _ e (fun q _ p' => ?_) d
      cases hq : P.instr q with
      | add _ _ | sub _ _ | nop _ =>
        simp only [e, hq]
        exact hTT .ZZ (by simp) q p'
      | test r q0 _ =>
        simp only [e, hq]
        by_cases h0 : q0 = p
        · simp only [h0, ↓reduceIte]; exact hTT (.ZC r) (by simp) q p'
        · simp only [h0, ↓reduceIte]; exact hTT .ZU (by simp) q p'

/-- Every coefficient of `diffMap P.quadPoly (.s0 u) (.s0 v)` lies in `{-1, 0, 1}` whenever
`u ≠ v`. -/
theorem diffMap_quadPoly_coeff_mem_of_ne {P : Prog Λ} (hNF : P.NF) {u v : HomVar Λ} (huv : u ≠ v)
    (o : Option (QuadVar Λ)) (d : Option (QuadVar Λ) →₀ ℕ) :
    (diffMap P.quadPoly (.s0 u) (.s0 v) o).coeff d ∈ ({-1, 0, 1} : Set ℤ) := by
  have hren : ∀ (φ : MvPolynomial (QuadVar Λ) ℤ) (hφ : ∀ d', φ.coeff d' ∈ ({-1, 0, 1} : Set ℤ)),
      (MvPolynomial.rename (some : QuadVar Λ → Option (QuadVar Λ)) φ).coeff d ∈
        ({-1, 0, 1} : Set ℤ) := by
    intro φ hφ
    by_cases hd : ∃ d', Finsupp.mapDomain some d' = d
    · obtain ⟨d', rfl⟩ := hd
      rw [MvPolynomial.coeff_rename_mapDomain some (Option.some_injective _) φ d']
      exact hφ d'
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ fun d' h' => False.elim (hd ⟨d', h'⟩)]
      simp
  cases o with
  | some w =>
    refine hren (P.quadPoly w) fun d' => ?_
    have hm := P.quadPoly_coeff_mem hNF w d'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    rcases hm with h | h <;> simp [h]
  | none =>
    refine hren (P.quadPoly (.s0 v) - P.quadPoly (.s0 u)) fun d' => ?_
    have hsq : ∀ w : HomVar Λ, P.quadPoly (.s0 w) =
        MvPolynomial.monomial (Finsupp.single (QuadVar.s3 w) 2) (1 : ℤ) := fun w => by
      simp only [quadPoly, quadStep, Q4]
      change MvPolynomial.monomial (Finsupp.single (QuadVar.s3 w) 1) (1 : ℤ) *
          MvPolynomial.monomial (Finsupp.single (QuadVar.s3 w) 1) (1 : ℤ) = _
      rw [MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
    rw [MvPolynomial.coeff_sub, hsq v, hsq u,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2
    · exfalso
      have heq := DFunLike.congr_fun (h1.trans h2.symm) (QuadVar.s3 v)
      rw [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne fun h => huv (QuadVar.s3.inj h).symm] at heq
      omega
    · simp
    · simp
    · simp

/-- Every coefficient of `diffMap P.quadPoly (.s0 (.T h)) (.s0 .Z)` lies in `{-1, 0, 1}`. -/
theorem diffMap_quadPoly_coeff_mem {P : Prog Λ} (hNF : P.NF) (h : Λ) (o : Option (QuadVar Λ))
    (d : Option (QuadVar Λ) →₀ ℕ) :
    (diffMap P.quadPoly (.s0 (.T h)) (.s0 .Z) o).coeff d ∈ ({-1, 0, 1} : Set ℤ) :=
  P.diffMap_quadPoly_coeff_mem_of_ne hNF (by simp) o d

end Prog

/-! ## Machine-level simulation for the quadratic map -/

namespace Machine

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The homogeneous degree-2 polynomial map of a two-counter machine `M`. -/
noncomputable def quadPoly (M : Machine Q) (w : QuadVar (Loc Q)) :
    MvPolynomial (QuadVar (Loc Q)) ℤ :=
  M.compile.quadPoly w

theorem quadPoly_isHomogeneous (M : Machine Q) (w : QuadVar (Loc Q)) :
    (M.quadPoly w).IsHomogeneous 2 :=
  M.compile.quadPoly_isHomogeneous w

theorem quadPoly_coeff_mem (M : Machine Q) (w : QuadVar (Loc Q)) (d : QuadVar (Loc Q) →₀ ℕ) :
    (M.quadPoly w).coeff d ∈ ({0, 1} : Set ℤ) :=
  M.compile.quadPoly_coeff_mem M.compile_NF w d

/-- Pre-filled integer start point of `M.quadPoly` for configuration `c`. -/
def quadStart (M : Machine Q) (c : Config Q) (w : QuadVar (Loc Q)) : ℤ :=
  (M.compile.quadStartOf (Prog.homStartNat (embed c)) w : ℕ)

/-- The orbit of `M.quadStart c` under `M.quadPoly`. -/
noncomputable def quadOrbit (M : Machine Q) (c : Config Q) (t : ℕ) : QuadVar (Loc Q) → ℤ :=
  polyOrbit M.quadPoly (M.quadStart c) t

theorem quadOrbit_s0_eq_mul_homOrbit (M : Machine Q) (c : Config Q) (t : ℕ) :
    ∃ k : ℤ, 0 < k ∧ ∀ v : HomVar (Loc Q),
      M.quadOrbit c t (.s0 v) = k * M.homOrbit c ((t + 3) / 4) v := by
  obtain ⟨k, hk, hcoord⟩ := M.compile.H16_orbit_eq_mul_H (Prog.homStartNat (embed c))
    (fun n => Prog.hom_Z_pos M.compile_NF (embed c) (fun m _ _ h => M.safe c m h) n)
    ((t + 3) / 4)
  refine ⟨(k : ℤ), by exact_mod_cast hk, fun v => ?_⟩
  change polyOrbit M.compile.quadPoly
      (fun w => ((M.compile.quadStartOf (Prog.homStartNat (embed c)) w : ℕ) : ℤ)) t (.s0 v) = _
  rw [Prog.polyOrbit_quadPoly_natCast, Prog.quadStep_iterate_s0, hcoord v, M.homOrbit_eq]
  push_cast
  rfl

/-- Halting equivalence for the homogeneous degree-2 map. -/
theorem quad_halts_iff (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔ ∃ t, M.quadOrbit c t (.s0 .Z) < M.quadOrbit c t (.s0 (.T (.main h))) := by
  rw [M.hom_halts_iff c hh]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨4 * n, ?_⟩
    obtain ⟨k, hk, hcoord⟩ := M.quadOrbit_s0_eq_mul_homOrbit c (4 * n)
    have hq : (4 * n + 3) / 4 = n := by omega
    rw [hcoord .Z, hcoord (.T (.main h)), hq]
    exact mul_lt_mul_of_pos_left hn hk
  · rintro ⟨t, ht⟩
    obtain ⟨k, hk, hcoord⟩ := M.quadOrbit_s0_eq_mul_homOrbit c t
    rw [hcoord .Z, hcoord (.T (.main h))] at ht
    exact ⟨(t + 3) / 4, lt_of_mul_lt_mul_left ht hk.le⟩

/-- Strict positivity equivalence for the homogeneous degree-2 map. -/
theorem quad_not_halts_iff_forall_pos (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    ¬ M.Halts c ↔
      ∀ t, 0 < M.quadOrbit c t (.s0 .Z) - M.quadOrbit c t (.s0 (.T (.main h))) := by
  rw [M.hom_not_halts_iff_forall_pos c hh]
  constructor
  · intro hn t
    obtain ⟨k, hk, hcoord⟩ := M.quadOrbit_s0_eq_mul_homOrbit c t
    rw [hcoord .Z, hcoord (.T (.main h)), ← mul_sub]
    exact mul_pos hk (hn ((t + 3) / 4))
  · intro hn n
    obtain ⟨k, hk, hcoord⟩ := M.quadOrbit_s0_eq_mul_homOrbit c (4 * n)
    have hq : (4 * n + 3) / 4 = n := by omega
    have ht := hn (4 * n)
    rw [hcoord .Z, hcoord (.T (.main h)), hq, ← mul_sub] at ht
    exact pos_of_mul_pos_right ht hk.le

/-- Nonnegative positivity (from step `1`) for the homogeneous degree-2 map. -/
theorem quad_not_halts_iff_forall_nonneg_succ (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    ¬ M.Halts c ↔
      ∀ t, 0 ≤ M.quadOrbit c (t + 1) (.s0 .Z) - M.quadOrbit c (t + 1) (.s0 (.T (.main h))) := by
  constructor
  · intro hn t
    exact ((M.quad_not_halts_iff_forall_pos c hh).mp hn (t + 1)).le
  · intro hn hH
    obtain ⟨N, hN⟩ := (M.hom_halts_iff_eventually c hh).mp hH
    obtain ⟨k, hk, hcoord⟩ := M.quadOrbit_s0_eq_mul_homOrbit c (4 * (N + 1))
    have hq : (4 * (N + 1) + 3) / 4 = N + 1 := by omega
    have h1 := hn (4 * N + 3)
    rw [show 4 * N + 3 + 1 = 4 * (N + 1) by omega, hcoord .Z, hcoord (.T (.main h)), hq,
      ← mul_sub] at h1
    have h2 : M.homOrbit c (N + 1) .Z < M.homOrbit c (N + 1) (.T (.main h)) :=
      hN (N + 1) (Nat.le_succ N)
    have h3 : 0 ≤ M.homOrbit c (N + 1) .Z - M.homOrbit c (N + 1) (.T (.main h)) :=
      nonneg_of_mul_nonneg_right h1 hk
    linarith

/-- Along the quadratic orbit, `Z(t) ≠ T_q(t)` in stage `0` at every step `t`. -/
theorem quadOrbit_ne (M : Machine Q) (c : Config Q) (t : ℕ) (q : Q) :
    M.quadOrbit c t (.s0 .Z) ≠ M.quadOrbit c t (.s0 (.T (.main q))) := by
  obtain ⟨k, hk, hcoord⟩ := M.quadOrbit_s0_eq_mul_homOrbit c t
  rw [hcoord .Z, hcoord (.T (.main q)), ne_eq, mul_right_inj' hk.ne']
  exact M.homOrbit_ne c ((t + 3) / 4) q

/-- Eventual halting equivalence for the homogeneous degree-2 map. -/
theorem quad_halts_iff_eventually (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔
      ∃ N, ∀ t, N ≤ t → M.quadOrbit c t (.s0 .Z) < M.quadOrbit c t (.s0 (.T (.main h))) := by
  constructor
  · intro hH
    obtain ⟨N, hN⟩ := (M.hom_halts_iff_eventually c hh).mp hH
    refine ⟨4 * N, fun t ht => ?_⟩
    obtain ⟨k, hk, hcoord⟩ := M.quadOrbit_s0_eq_mul_homOrbit c t
    rw [hcoord .Z, hcoord (.T (.main h))]
    exact mul_lt_mul_of_pos_left (hN ((t + 3) / 4) (by omega)) hk
  · rintro ⟨N, hN⟩
    exact (M.quad_halts_iff c hh).mpr ⟨N, hN N le_rfl⟩

/-- Nonnegative eventual halting equivalence for the homogeneous degree-2 map. -/
theorem quad_halts_iff_eventually_le (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔
      ∃ N, ∀ t, N ≤ t → M.quadOrbit c t (.s0 .Z) ≤ M.quadOrbit c t (.s0 (.T (.main h))) := by
  rw [M.quad_halts_iff_eventually c hh]
  refine exists_congr fun N => forall₂_congr fun t _ => ?_
  exact (le_iff_lt_or_eq.trans (or_iff_left (M.quadOrbit_ne c t h))).symm

end Machine

end PolynomialPositivity
