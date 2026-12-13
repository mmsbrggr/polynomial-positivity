module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic

/-!
# Max-plus maps and their polynomial lift

This file formalizes max-plus maps and their lift. A max-plus map `F : Map σ` assigns to
each coordinate `i : σ` a finite set of terms `d + x_{j₁} + … + x_{jₑ}`, where `d : ℕ` is a
nonnegative integer constant and `vars : List σ` lists the summands (with multiplicity; an empty
list evaluates to `d`, matching `0^0 = 1` in the lift).

The polynomial lift introduces the unit `b` as coordinate `none` alongside `some i` (`X_i`):
* `L_i(X, b) = ∑_{t ∈ terms i} b^d · ∏_{j ∈ vars} X_j` (`Map.liftStep`);
* `G(X, b) = (L_1^2, …, L_k^2, b^2)` (`Map.lift`, as polynomials `Map.poly`).
-/

@[expose] public section

namespace PolynomialPositivity

namespace MaxPlus

/-- A max-plus term `d + x_{j₁} + … + x_{jₑ}` with constant `const : ℕ` and variables
`vars : List σ`. -/
@[ext]
structure Term (σ : Type) where
  /-- Nonnegative integer constant (exponent of the unit `b` in the lift). -/
  const : ℕ
  /-- The coordinates summed in the term (with multiplicity). -/
  vars : List σ
  deriving DecidableEq

/-- A max-plus map on coordinates `σ`: each coordinate is the maximum of a finite
set of terms. -/
structure Map (σ : Type) where
  /-- The finite set of terms for each coordinate. -/
  terms : σ → Finset (Term σ)

namespace Term

variable {σ : Type}

/-- Max-plus evaluation of a term at `x : σ → WithBot ℝ`. -/
noncomputable def eval (t : Term σ) (x : σ → WithBot ℝ) : WithBot ℝ :=
  ((t.const : ℝ) : WithBot ℝ) + (t.vars.map x).sum

/-- Lifted monomial `b^d · ∏_{j ∈ vars} X_j` on `Option σ` (`none` is the unit `b`). -/
def evalLift {R : Type} [CommSemiring R] (t : Term σ) (x : Option σ → R) : R :=
  x none ^ t.const * (t.vars.map fun j => x (some j)).prod

/-- Ring homomorphisms commute with `evalLift`. -/
theorem map_evalLift {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (t : Term σ) (x : Option σ → R) :
    f (t.evalLift x) = t.evalLift (fun w => f (x w)) := by
  simp [evalLift, map_mul, map_pow, map_list_prod, List.map_map, Function.comp_def]

/-- Exponent vector of `t.evalLift` as a `Finsupp`. -/
noncomputable def monom (t : Term σ) : Option σ →₀ ℕ :=
  Finsupp.single none t.const + (t.vars.map fun j => Finsupp.single (some j) 1).sum

/-- Evaluating `t.evalLift` at polynomial variables yields the single monomial
`monomial t.monom 1`. -/
theorem evalLift_eq_monomial (t : Term σ) :
    t.evalLift (fun w => (MvPolynomial.X w : MvPolynomial (Option σ) ℤ)) =
      MvPolynomial.monomial t.monom 1 := by
  unfold evalLift monom
  have hprod : ∀ l : List σ,
      (l.map fun j => (MvPolynomial.X (some j) : MvPolynomial (Option σ) ℤ)).prod =
        MvPolynomial.monomial (l.map fun j => Finsupp.single (some j) 1).sum 1 := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
      change MvPolynomial.monomial (Finsupp.single (some j) 1) 1 * _ = _
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [MvPolynomial.X_pow_eq_monomial, hprod, MvPolynomial.monomial_mul_monomial, mul_one]

/-- The sum of exponents of `t.monom` equals `t.const + t.vars.length`. -/
theorem monom_sum (t : Term σ) :
    t.monom.sum (fun _ => id) = t.const + t.vars.length := by
  unfold monom
  have hsum : ∀ l : List σ,
      ((l.map fun j => Finsupp.single (some j) (1 : ℕ)).sum).sum (fun _ => id) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih]
      simp [Nat.add_comm]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
    hsum]
  rfl

/-- The total degree of `t.evalLift` as a polynomial is at most `t.const + t.vars.length`. -/
theorem evalLift_totalDegree_le (t : Term σ) :
    (t.evalLift (fun w => (MvPolynomial.X w : MvPolynomial (Option σ) ℤ))).totalDegree ≤
      t.const + t.vars.length := by
  rw [evalLift_eq_monomial, ← monom_sum]
  exact MvPolynomial.totalDegree_monomial_le _ (1 : ℤ)

end Term

namespace Map

variable {σ : Type}

/-- Max-plus evaluation `F_i(x) = max_{t ∈ terms i} t.eval x` in `WithBot ℝ` (empty set gives
`⊥`, i.e., `-∞`). -/
noncomputable def eval (F : Map σ) (x : σ → WithBot ℝ) (i : σ) : WithBot ℝ :=
  (F.terms i).sup fun t => t.eval x

/-- Pre-squaring step `(L_1, …, L_k, b)` of the lift on `Option σ` (`none` is the unit `b`). -/
def liftStep {R : Type} [CommSemiring R] (F : Map σ) (x : Option σ → R) : Option σ → R
  | none => x none
  | some i => ∑ t ∈ F.terms i, t.evalLift x

/-- The polynomial lift `G = (L_1^2, …, L_k^2, b^2)` of a max-plus map `F`. -/
def lift {R : Type} [CommSemiring R] (F : Map σ) (x : Option σ → R) (w : Option σ) : R :=
  F.liftStep x w ^ 2

/-- Ring homomorphisms commute with `liftStep`. -/
theorem map_liftStep {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (F : Map σ) (x : Option σ → R) (w : Option σ) :
    f (F.liftStep x w) = F.liftStep (fun u => f (x u)) w := by
  cases w with
  | none => rfl
  | some i =>
    simp only [liftStep, map_sum]
    exact Finset.sum_congr rfl fun t _ => t.map_evalLift f x

/-- Ring homomorphisms commute with `lift`. -/
theorem map_lift {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (F : Map σ) (x : Option σ → R) (w : Option σ) :
    f (F.lift x w) = F.lift (fun u => f (x u)) w := by
  simp [lift, map_liftStep]

/-- The unit coordinate `b` squares at every step: `b(n) = b(0)^(2^n)`. -/
theorem lift_none_iterate {R : Type} [CommSemiring R] (F : Map σ) (x0 : Option σ → R) (n : ℕ) :
    (F.lift)^[n] x0 none = x0 none ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((F.lift)^[n] x0 none) ^ 2 = _
    rw [ih, ← pow_mul, pow_succ]

/-- The lifted polynomial map `G : Option σ → MvPolynomial (Option σ) ℤ`. -/
noncomputable def poly (F : Map σ) (w : Option σ) : MvPolynomial (Option σ) ℤ :=
  F.lift (fun u => MvPolynomial.X u) w

/-- Evaluating `F.poly` at an integer point gives `F.lift` at that point. -/
theorem eval_poly (F : Map σ) (x : Option σ → ℤ) (w : Option σ) :
    MvPolynomial.eval x (F.poly w) = F.lift x w := by
  simp [poly, map_lift]

/-- If every term has degree `const + vars.length ≤ d` (`d ≥ 1`), then every coordinate of
`F.poly` has total degree at most `2 * d`. -/
theorem poly_totalDegree_le (F : Map σ) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ i, ∀ t ∈ F.terms i, t.const + t.vars.length ≤ d) (w : Option σ) :
    (F.poly w).totalDegree ≤ 2 * d := by
  have hstep :
      (F.liftStep (fun u => (MvPolynomial.X u : MvPolynomial (Option σ) ℤ)) w).totalDegree ≤ d := by
    cases w with
    | none =>
      simpa [liftStep] using (MvPolynomial.totalDegree_X (R := ℤ) (none : Option σ)).le.trans hd
    | some i =>
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun t ht => ?_
      exact t.evalLift_totalDegree_le.trans (hdeg i t ht)
  unfold poly lift
  exact (MvPolynomial.totalDegree_pow _ 2).trans (by omega)

/-- Every term `t ∈ F.terms i` contributes a monomial of degree `2 * (t.const + t.vars.length)`
to `F.poly (some i)` with positive coefficient, giving a lower bound on its total degree. -/
theorem le_poly_totalDegree (F : Map σ) {i : σ} {t : Term σ} (ht : t ∈ F.terms i) :
    2 * (t.const + t.vars.length) ≤ (F.poly (some i)).totalDegree := by
  classical
  have hpoly : F.poly (some i) =
      (∑ u ∈ F.terms i, MvPolynomial.monomial u.monom (1 : ℤ)) ^ 2 := by
    simp only [poly, lift, liftStep]
    congr 1
    exact Finset.sum_congr rfl fun u _ => u.evalLift_eq_monomial
  have hcoeff : (F.poly (some i)).coeff (t.monom + t.monom) =
      (((F.terms i ×ˢ F.terms i).filter fun p =>
        p.1.monom + p.2.monom = t.monom + t.monom).card : ℤ) := by
    rw [hpoly, sq, Finset.sum_mul_sum, ← Finset.sum_product', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    rw [Finset.sum_boole]
  have hmem : (t, t) ∈ (F.terms i ×ˢ F.terms i).filter fun p =>
      p.1.monom + p.2.monom = t.monom + t.monom := by
    simp [ht]
  have hsupp : t.monom + t.monom ∈ (F.poly (some i)).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact_mod_cast (Finset.card_pos.2 ⟨(t, t), hmem⟩).ne'
  have hdeg := MvPolynomial.le_totalDegree hsupp
  have hsum : (t.monom + t.monom).sum (fun _ e => e) = 2 * (t.const + t.vars.length) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    change t.monom.sum (fun _ => id) + t.monom.sum (fun _ => id) = _
    rw [t.monom_sum, two_mul]
  exact hsum ▸ hdeg

end Map

end MaxPlus

end PolynomialPositivity
