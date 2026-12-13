module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial maps over the integers

General operations on integer polynomial maps `G : σ → MvPolynomial σ ℤ` used across the
development:

* `polyOrbit`: the orbit `X(n) = G^n(X(0))` of an integer point;
* `PolyLoopHalts`: halting of a loop `while (guard X) X := G(X)`;
* `diffMap`, `diffStart`: adding a coordinate `D' = G_j - G_i` for Positivity;
* `renameMap`: renaming variables along a bijection `σ ≃ τ`;
* `sq_sum_monomial_coeff_mem`: if every monomial in a sum is uniquely tagged with exponent `2` on
  its own variable, then every coefficient of its square lies in `{0, 1, 2}`.
-/

@[expose] public section

namespace PolynomialPositivity

/-- The orbit of an integer point `x` under a polynomial map `G`: `polyOrbit G x n` is the
`n`-th iterate of `y ↦ (G_v(y))_v` at `x`. -/
noncomputable def polyOrbit {σ : Type} (G : σ → MvPolynomial σ ℤ) (x : σ → ℤ) (n : ℕ) : σ → ℤ :=
  (fun y v => MvPolynomial.eval y (G v))^[n] x

theorem polyOrbit_succ {σ : Type} (G : σ → MvPolynomial σ ℤ) (x : σ → ℤ) (n : ℕ) (v : σ) :
    polyOrbit G x (n + 1) v = MvPolynomial.eval (polyOrbit G x n) (G v) := by
  simp only [polyOrbit, Function.iterate_succ_apply']

/-- Halting of the loop `while (guard X) X := G(X)`: the loop halts on `x` if either `guard x`
already fails, or `guard x` holds and the loop halts after one iteration `X := G(X)`. -/
inductive PolyLoopHalts {σ : Type} (G : σ → MvPolynomial σ ℤ) (guard : (σ → ℤ) → Prop) :
    (σ → ℤ) → Prop
  /-- The guard fails, so the loop exits immediately. -/
  | stop {x} : ¬ guard x → PolyLoopHalts G guard x
  /-- The guard holds, so the loop executes one iteration and continues. -/
  | step {x} : guard x → PolyLoopHalts G guard (fun v => MvPolynomial.eval x (G v)) →
      PolyLoopHalts G guard x

/-- The loop `while (guard X) X := G(X)` halts on `x` iff the guard fails after some number of
iterations of `G`. -/
theorem polyLoopHalts_iff {σ : Type} (G : σ → MvPolynomial σ ℤ) (guard : (σ → ℤ) → Prop)
    (x : σ → ℤ) :
    PolyLoopHalts G guard x ↔ ∃ n, ¬ guard (polyOrbit G x n) := by
  constructor
  · intro h
    induction h with
    | stop hng => exact ⟨0, hng⟩
    | step _ _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simpa [polyOrbit, Function.iterate_succ_apply] using hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero => exact .stop hn
    | succ n ih =>
      by_cases hg : guard x
      · exact .step hg (ih _ (by simpa [polyOrbit, Function.iterate_succ_apply] using hn))
      · exact .stop hg

/-- The polynomial map `G` extended by one coordinate `none` with update `G j - G i`. -/
noncomputable def diffMap {σ : Type} (G : σ → MvPolynomial σ ℤ) (i j : σ) :
    Option σ → MvPolynomial (Option σ) ℤ
  | none => MvPolynomial.rename some (G j - G i)
  | some v => MvPolynomial.rename some (G v)

/-- A start point for `diffMap`: `x` on the original coordinates and `w` on the added one. -/
def diffStart {σ : Type} (x : σ → ℤ) (w : ℤ) : Option σ → ℤ
  | none => w
  | some v => x v

theorem polyOrbit_diffMap_some {σ : Type} (G : σ → MvPolynomial σ ℤ) (x : σ → ℤ) (w : ℤ)
    (i j : σ) (n : ℕ) (v : σ) :
    polyOrbit (diffMap G i j) (diffStart x w) n (some v) = polyOrbit G x n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have h : polyOrbit (diffMap G i j) (diffStart x w) n ∘ some = polyOrbit G x n := funext ih
    rw [polyOrbit_succ, polyOrbit_succ]
    change MvPolynomial.eval _ (MvPolynomial.rename some (G v)) = _
    rw [MvPolynomial.eval_rename, h]

/-- After the first step, the added coordinate of `diffMap` equals `x_j - x_i`, regardless of its
initial value. -/
theorem polyOrbit_diffMap_none_succ {σ : Type} (G : σ → MvPolynomial σ ℤ) (x : σ → ℤ) (w : ℤ)
    (i j : σ) (n : ℕ) :
    polyOrbit (diffMap G i j) (diffStart x w) (n + 1) none =
      polyOrbit G x (n + 1) j - polyOrbit G x (n + 1) i := by
  have h : polyOrbit (diffMap G i j) (diffStart x w) n ∘ some = polyOrbit G x n :=
    funext (polyOrbit_diffMap_some G x w i j n)
  rw [polyOrbit_succ, polyOrbit_succ, polyOrbit_succ]
  change MvPolynomial.eval _ (MvPolynomial.rename some (G j - G i)) = _
  rw [MvPolynomial.eval_rename, h, map_sub]

/-- With initial value `x j - x i`, the added coordinate of `diffMap` equals `x_j - x_i` at every
step. -/
theorem polyOrbit_diffMap_none {σ : Type} (G : σ → MvPolynomial σ ℤ) (x : σ → ℤ) (i j : σ)
    (n : ℕ) :
    polyOrbit (diffMap G i j) (diffStart x (x j - x i)) n none =
      polyOrbit G x n j - polyOrbit G x n i := by
  cases n with
  | zero => rfl
  | succ n => exact polyOrbit_diffMap_none_succ G x _ i j n

/-- Regardless of the initial value of the added coordinate, `diffMap G i j` has nonnegative added
coordinate for all sufficiently large `n` iff `x_i(n) ≤ x_j(n)` for all sufficiently large `n`. -/
theorem eventually_nonneg_polyOrbit_diffMap_iff {σ : Type} (G : σ → MvPolynomial σ ℤ)
    (x : σ → ℤ) (w : ℤ) (i j : σ) :
    (∃ N, ∀ n, N ≤ n → 0 ≤ polyOrbit (diffMap G i j) (diffStart x w) n none) ↔
      ∃ N, ∀ n, N ≤ n → polyOrbit G x n i ≤ polyOrbit G x n j := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      have h := hN (m + 1) (by omega)
      rwa [polyOrbit_diffMap_none_succ, sub_nonneg] at h
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      rw [polyOrbit_diffMap_none_succ, sub_nonneg]
      exact hN (m + 1) (by omega)

theorem diffMap_isHomogeneous {σ : Type} {G : σ → MvPolynomial σ ℤ} {i j : σ} {d : ℕ}
    (hG : ∀ v, (G v).IsHomogeneous d) (w : Option σ) :
    (diffMap G i j w).IsHomogeneous d := by
  cases w with
  | none => exact ((hG j).sub (hG i)).rename_isHomogeneous
  | some v => exact (hG v).rename_isHomogeneous

/-- A polynomial map with its variables renamed along an equivalence `e : σ ≃ τ`. -/
noncomputable def renameMap {σ τ : Type} (e : σ ≃ τ) (G : σ → MvPolynomial σ ℤ) (t : τ) :
    MvPolynomial τ ℤ :=
  MvPolynomial.rename e (G (e.symm t))

theorem polyOrbit_renameMap {σ τ : Type} (e : σ ≃ τ) (G : σ → MvPolynomial σ ℤ) (x : σ → ℤ)
    (n : ℕ) (t : τ) :
    polyOrbit (renameMap e G) (fun t => x (e.symm t)) n t = polyOrbit G x n (e.symm t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have h : polyOrbit (renameMap e G) (fun t => x (e.symm t)) n ∘ e = polyOrbit G x n := by
      funext s
      simp [ih]
    rw [polyOrbit_succ, polyOrbit_succ]
    change MvPolynomial.eval _ (MvPolynomial.rename e (G (e.symm t))) = _
    rw [MvPolynomial.eval_rename, h]

theorem renameMap_coeff {σ τ : Type} (e : σ ≃ τ) (G : σ → MvPolynomial σ ℤ) (t : τ)
    (d : τ →₀ ℕ) :
    (renameMap e G t).coeff d = (G (e.symm t)).coeff (Finsupp.mapDomain e.symm d) := by
  unfold renameMap
  have hd : Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) = d := by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : e ∘ e.symm = id := funext e.apply_symm_apply
    rw [hcomp, Finsupp.mapDomain_id]
  conv_lhs => rw [← hd]
  exact MvPolynomial.coeff_rename_mapDomain e e.injective (G (e.symm t)) _

/-- If every monomial in `∑ q ∈ S, X^{e q}` carries exponent `2` on `tag q` and `0` on `tag p`
for all `p ≠ q`, then every coefficient of its square lies in `{0, 1, 2}`. -/
theorem sq_sum_monomial_coeff_mem {Λ σ : Type} [DecidableEq Λ] (tag : Λ → σ) (S : Finset Λ)
    (e : Λ → σ →₀ ℕ) (he : ∀ q ∈ S, ∀ p, e q (tag p) = if p = q then 2 else 0) (d : σ →₀ ℕ) :
    ((∑ q ∈ S, MvPolynomial.monomial (e q) (1 : ℤ)) ^ 2).coeff d ∈ ({0, 1, 2} : Set ℤ) := by
  classical
  have hcoeff : ((∑ q ∈ S, MvPolynomial.monomial (e q) (1 : ℤ)) ^ 2).coeff d =
      (((S ×ˢ S).filter fun x => e x.1 + e x.2 = d).card : ℤ) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    rw [Finset.sum_boole]
  rw [hcoeff]
  set A := (S ×ˢ S).filter fun x => e x.1 + e x.2 = d
  have hcard : A.card ≤ 2 := by
    rcases A.eq_empty_or_nonempty with hemp | ⟨⟨q₀, p₀⟩, h0⟩
    · simp [hemp]
    · have hsub : A ⊆ ({(q₀, p₀), (p₀, q₀)} : Finset (Λ × Λ)) := by
        intro ⟨q, p⟩ hqp
        simp only [A, Finset.mem_filter, Finset.mem_product] at h0 hqp
        obtain ⟨⟨hq₀, hp₀⟩, hd₀⟩ := h0
        obtain ⟨⟨hq, hp⟩, hdqp⟩ := hqp
        have heq : ∀ r, e q (tag r) + e p (tag r) = e q₀ (tag r) + e p₀ (tag r) := fun r => by
          simpa using DFunLike.congr_fun (hdqp.trans hd₀.symm) (tag r)
        have h1 := heq q₀
        rw [he q hq q₀, he p hp q₀, he q₀ hq₀ q₀, he p₀ hp₀ q₀, ite_eq_left rfl] at h1
        have hor : q₀ = q ∨ q₀ = p := by
          by_contra h
          push Not at h
          rw [ite_eq_right h.1, ite_eq_right h.2] at h1
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rcases hor with rfl | rfl
        · left
          have h2 := heq p₀
          rw [he q₀ hq₀ p₀, he p hp p₀, he p₀ hp₀ p₀, ite_eq_left rfl] at h2
          have hp_eq : p₀ = p := by
            by_contra hne
            rw [ite_eq_right hne] at h2
            omega
          exact ⟨rfl, hp_eq.symm⟩
        · right
          have h2 := heq p₀
          rw [he q hq p₀, he q₀ hq₀ p₀, he p₀ hp₀ p₀, ite_eq_left rfl] at h2
          have hq_eq : p₀ = q := by
            by_contra hne
            rw [ite_eq_right hne] at h2
            omega
          exact ⟨hq_eq.symm, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hcases with h | h | h <;> simp [h]

end PolynomialPositivity
