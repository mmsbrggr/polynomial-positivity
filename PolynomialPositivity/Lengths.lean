module

public import PolynomialPositivity.MaxPlus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity.Finset

/-!
# The Lengths Lemma, pseudo-orbits, and stretching

This file formalizes the rest of Section 2 of the paper, independently of counter machines:

* `length B n`: the step-`n` length `ℓ_n(A) = log(A) / (2^n · log B)` in `WithBot ℝ` (sending
  `A ≤ 0` to `⊥`, i.e., `-∞`).
* `length_sq` and `length_sum_bounds` (**Lemma 3**, the Lengths Lemma): squaring preserves length
  under the squared unit, and the length of a sum of at most `m` nonnegative numbers lies between
  their maximum and their maximum plus `log_B(m) / 2^n`.
* `PseudoStep`, `PseudoOrbit`, `ErrorBudget`, `lengths_lemma`, `sum_stepErr_lt` (**inequality (1)**
  and pseudo-orbits): the lengths of the orbit of the lift `G = F.lift` form a pseudo-orbit of `F`
  with step errors `ε_n = log_B(m) / 2^n` and partial sums `< 2 log_B(m)`.
* `stretchMap`, `stretch_length_gt_one` (**Example 5**, stretching): `F(x) = max(2x, 0)` has exact
  orbit `0` from `0`, while its lift `X' = (X^2 + 1)^2` from `X = 1` reaches length `> 1` for every
  base `B ≥ 2`.
-/

@[expose] public section

namespace PolynomialPositivity

namespace MaxPlus

variable {σ : Type}

/-! ## Pseudo-orbits -/

/-- One step of a pseudo-orbit of `F` with error bound `ε`:
`F_i(x) ≤ x'_i ≤ F_i(x) + ε` for every coordinate `i`. -/
def PseudoStep (F : Map σ) (ε : ℝ) (x x' : σ → WithBot ℝ) : Prop :=
  ∀ i, F.eval x i ≤ x' i ∧ x' i ≤ F.eval x i + (ε : WithBot ℝ)

theorem PseudoStep.exists_coe {F : Map σ} {ε : ℝ} {x x' : σ → WithBot ℝ}
    (hstep : PseudoStep F ε x x') {i : σ} {r : ℝ} (hi : F.eval x i = (r : WithBot ℝ)) :
    ∃ r' : ℝ, x' i = (r' : WithBot ℝ) ∧ r ≤ r' ∧ r' ≤ r + ε := by
  obtain ⟨hlo, hhi⟩ := hstep i
  rw [hi] at hlo hhi
  rw [← WithBot.coe_add] at hhi
  cases hval : x' i with
  | bot =>
    rw [hval] at hlo
    exact absurd hlo (not_le_of_gt (WithBot.bot_lt_coe r))
  | coe r' =>
    rw [hval, WithBot.coe_le_coe] at hlo hhi
    exact ⟨r', rfl, hlo, hhi⟩

theorem PseudoStep.le_coe {F : Map σ} {ε : ℝ} {x x' : σ → WithBot ℝ}
    (hstep : PseudoStep F ε x x') {i : σ} {u : ℝ} (hu : F.eval x i ≤ (u : WithBot ℝ)) :
    x' i ≤ ((u + ε : ℝ) : WithBot ℝ) := by
  calc x' i ≤ F.eval x i + (ε : WithBot ℝ) := (hstep i).2
    _ ≤ (u : WithBot ℝ) + (ε : WithBot ℝ) := add_le_add hu le_rfl
    _ = ((u + ε : ℝ) : WithBot ℝ) := (WithBot.coe_add u ε).symm

/-- A pseudo-orbit of `F` with errors `ε : ℕ → ℝ` (Section 2, inequality (1)). -/
def PseudoOrbit (F : Map σ) (ε : ℕ → ℝ) (x : ℕ → σ → WithBot ℝ) : Prop :=
  ∀ n, PseudoStep F (ε n) (x n) (x (n + 1))

/-- A nonnegative error sequence `ε` whose partial sums stay at most `E`. -/
def ErrorBudget (ε : ℕ → ℝ) (E : ℝ) : Prop :=
  (∀ k, 0 ≤ ε k) ∧ ∀ n, ∑ k ∈ Finset.range n, ε k ≤ E

/-! ## Step-`n` lengths `ℓ_n` -/

/-- Finite part of the step-`n` length in unit `B^(2^n)`: `t ↦ log(t) / (2^n · log B)`. -/
noncomputable def lengthVal (B n : ℕ) (t : ℝ) : ℝ :=
  Real.log t / ((2 : ℝ) ^ n * Real.log (B : ℝ))

/-- Step-`n` length `ℓ_n(t)` in `WithBot ℝ`, sending `t ≤ 0` to `⊥` (`-∞`). -/
noncomputable def length (B n : ℕ) (t : ℝ) : WithBot ℝ :=
  if 0 < t then (lengthVal B n t : WithBot ℝ) else ⊥

/-- Vector of step-`n` lengths `x_i(n) = ℓ_n(X_i(n))` of a natural point `X : Option σ → ℕ`. -/
noncomputable def lengths (B n : ℕ) (X : Option σ → ℕ) (i : σ) : WithBot ℝ :=
  length B n (X (some i) : ℝ)

/-- Step-`n` error bound `ε_n = log_B(m) / 2^n = log(m) / (2^n · log B)`. -/
noncomputable def stepErr (m B n : ℕ) : ℝ :=
  Real.log (m : ℝ) / ((2 : ℝ) ^ n * Real.log (B : ℝ))

theorem log_nat_pos {B : ℕ} (hB : 2 ≤ B) : 0 < Real.log (B : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < B by omega))

theorem denom_pos {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : 0 < (2 : ℝ) ^ n * Real.log (B : ℝ) :=
  mul_pos (by positivity) (log_nat_pos hB)

theorem length_zero (B n : ℕ) : length B n 0 = ⊥ := by
  simp [length]

theorem length_pos {B n : ℕ} {t : ℝ} (ht : 0 < t) :
    length B n t = (lengthVal B n t : WithBot ℝ) := by
  simp [length, ht]

theorem length_one (B n : ℕ) : length B n 1 = 0 := by
  simp [length, lengthVal]

theorem lengthVal_mul (B n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lengthVal B n (a * b) = lengthVal B n a + lengthVal B n b := by
  unfold lengthVal
  rw [Real.log_mul ha.ne' hb.ne']
  ring

theorem lengthVal_pow (B n : ℕ) (a : ℝ) (k : ℕ) :
    lengthVal B n (a ^ k) = k * lengthVal B n a := by
  unfold lengthVal
  rw [Real.log_pow]
  ring

theorem lengthVal_sq (B n : ℕ) (a : ℝ) :
    lengthVal B (n + 1) (a ^ 2) = lengthVal B n a := by
  unfold lengthVal
  rw [Real.log_pow, pow_succ]
  push_cast
  ring

theorem length_mul (B n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    length B n (a * b) = length B n a + length B n b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [length]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [length]
  rw [length_pos (mul_pos ha' hb'), length_pos ha', length_pos hb', ← WithBot.coe_add,
    lengthVal_mul B n ha' hb']

theorem length_list_prod (B n : ℕ) (l : List ℝ) (hl : ∀ r ∈ l, 0 ≤ r) :
    length B n l.prod = (l.map (length B n)).sum := by
  induction l with
  | nil => simp [length_one]
  | cons a as ih =>
    have ha : 0 ≤ a := hl a List.mem_cons_self
    have has : ∀ r ∈ as, 0 ≤ r := fun r hr => hl r (List.mem_cons_of_mem a hr)
    rw [List.prod_cons, List.map_cons, List.sum_cons,
      length_mul B n ha (List.prod_nonneg has), ih has]

/-- **Lengths Lemma (squaring, Lemma 3):** squaring a nonnegative number does not change its length
when the unit is squared as well: `ℓ_{n+1}(A^2) = ℓ_n(A)`. -/
theorem length_sq (B n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    length B (n + 1) (a ^ 2) = length B n a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [length]
  rw [length_pos (pow_pos ha' 2), length_pos ha', lengthVal_sq]

theorem length_monotone {B : ℕ} (hB : 2 ≤ B) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    length B n a ≤ length B n b := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [length_zero]; exact bot_le
  have hb' : 0 < b := lt_of_lt_of_le ha' hab
  rw [length_pos ha', length_pos hb', WithBot.coe_le_coe]
  unfold lengthVal
  exact div_le_div_of_nonneg_right (Real.log_le_log ha' hab) (denom_pos hB n).le

theorem length_lt_iff {B : ℕ} (hB : 2 ≤ B) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    length B n a < length B n b ↔ a < b := by
  rcases ha.eq_or_lt with rfl | ha'
  · rcases hb.eq_or_lt with rfl | hb'
    · simp [length_zero]
    · simp [length_zero, length_pos hb', hb', WithBot.bot_lt_coe]
  · rcases hb.eq_or_lt with rfl | hb'
    · simp only [length_pos ha', length_zero, not_lt_bot, false_iff]
      linarith
    · rw [length_pos ha', length_pos hb', WithBot.coe_lt_coe]
      unfold lengthVal
      rw [div_lt_div_iff_of_pos_right (denom_pos hB n), Real.log_lt_log_iff ha' hb']

theorem lengthVal_unit_pow {B : ℕ} (hB : 2 ≤ B) (n k : ℕ) :
    lengthVal B n (((B ^ (2 ^ n)) ^ k : ℕ) : ℝ) = (k : ℝ) := by
  have hlog : Real.log (B : ℝ) ≠ 0 := (log_nat_pos hB).ne'
  have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_pow, lengthVal_pow, lengthVal_pow]
  unfold lengthVal
  push_cast
  field_simp

theorem length_pow_zero {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    length B 0 ((B ^ k : ℕ) : ℝ) = ((k : ℝ) : WithBot ℝ) := by
  have hpos : (0 : ℝ) < ((B ^ k : ℕ) : ℝ) := by
    have : 0 < B ^ k := pow_pos (by omega) k
    exact_mod_cast this
  rw [length_pos hpos]
  congr 1
  simpa using lengthVal_unit_pow hB 0 k

/-- **Lengths Lemma (sum, Lemma 3):** the length of a sum of at most `m` nonnegative reals lies
between their maximum length and their maximum length plus `log_B(m) / 2^n`. Combined with
`length_sq`, this gives the two-sided bound for `ℓ_{n+1}((A_1 + … + A_m)^2)`. -/
theorem length_sum_bounds {α : Type} {B m : ℕ} (hB : 2 ≤ B) (hm : 1 ≤ m)
    (n : ℕ) (s : Finset α) (hs : s.card ≤ m) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    (s.sup fun a => length B n (f a)) ≤ length B n (∑ a ∈ s, f a) ∧
      length B n (∑ a ∈ s, f a) ≤
        (s.sup fun a => length B n (f a)) + (stepErr m B n : WithBot ℝ) := by
  have hlower : (s.sup fun a => length B n (f a)) ≤ length B n (∑ a ∈ s, f a) :=
    Finset.sup_le fun a ha =>
      length_monotone hB n (hf a ha) (Finset.single_le_sum hf ha)
  refine ⟨hlower, ?_⟩
  by_cases hsum : ∑ a ∈ s, f a = 0
  · rw [hsum, length_zero]; exact bot_le
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    exact hsum rfl
  obtain ⟨a₀, ha₀, hmax⟩ := s.exists_max_image f hne
  have ha₀pos : 0 < f a₀ := by
    by_contra hle
    have h0 : ∀ a ∈ s, f a = 0 := fun a ha =>
      le_antisymm ((hmax a ha).trans (not_lt.mp hle)) (hf a ha)
    exact hsum (Finset.sum_eq_zero h0)
  have hle_sum : ∑ a ∈ s, f a ≤ (m : ℝ) * f a₀ :=
    calc ∑ a ∈ s, f a ≤ ∑ _a ∈ s, f a₀ := Finset.sum_le_sum fun a ha => hmax a ha
      _ = (s.card : ℝ) * f a₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * f a₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha₀pos.le
  have hsup : length B n (f a₀) ≤ s.sup fun a => length B n (f a) :=
    Finset.le_sup (f := fun a => length B n (f a)) ha₀
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsum_pos : 0 < ∑ a ∈ s, f a :=
    lt_of_lt_of_le ha₀pos (Finset.single_le_sum hf ha₀)
  calc length B n (∑ a ∈ s, f a)
      ≤ length B n ((m : ℝ) * f a₀) := length_monotone hB n hsum_pos.le hle_sum
    _ = length B n (f a₀) + (stepErr m B n : WithBot ℝ) := by
        rw [length_pos (mul_pos hmpos ha₀pos), length_pos ha₀pos, ← WithBot.coe_add]
        congr 1
        unfold lengthVal stepErr
        rw [Real.log_mul hmpos.ne' ha₀pos.ne']
        ring
    _ ≤ (s.sup fun a => length B n (f a)) + (stepErr m B n : WithBot ℝ) :=
        add_le_add hsup le_rfl

theorem stepErr_nonneg {m B : ℕ} (hm : 1 ≤ m) (hB : 2 ≤ B) (n : ℕ) :
    0 ≤ stepErr m B n := by
  unfold stepErr
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (denom_pos hB n).le

theorem sum_inv_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ k) = 2 - 1 / (2 : ℝ) ^ n * 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- **Total error bound (Section 2):** every partial sum of the step errors `ε_k = log_B(m) / 2^k`
is strictly less than `2 log_B(m)`. -/
theorem sum_stepErr_lt {m B : ℕ} (hm : 2 ≤ m) (hB : 2 ≤ B) (n : ℕ) :
    ∑ k ∈ Finset.range n, stepErr m B k < 2 * Real.log (m : ℝ) / Real.log (B : ℝ) := by
  have hsum : ∑ k ∈ Finset.range n, stepErr m B k =
      (Real.log (m : ℝ) / Real.log (B : ℝ)) * ∑ k ∈ Finset.range n, (1 / (2 : ℝ) ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold stepErr
    ring
  rw [hsum, sum_inv_two_pow]
  have hlog : 0 < Real.log (m : ℝ) / Real.log (B : ℝ) :=
    div_pos (log_nat_pos hm) (log_nat_pos hB)
  have h2 : 2 - 1 / (2 : ℝ) ^ n * 2 < 2 := by
    have : 0 < 1 / (2 : ℝ) ^ n * 2 := by positivity
    linarith
  calc (Real.log (m : ℝ) / Real.log (B : ℝ)) * (2 - 1 / (2 : ℝ) ^ n * 2)
      < (Real.log (m : ℝ) / Real.log (B : ℝ)) * 2 := mul_lt_mul_of_pos_left h2 hlog
    _ = 2 * Real.log (m : ℝ) / Real.log (B : ℝ) := by ring

theorem errorBudget_stepErr {m B : ℕ} {E : ℝ} (hm : 2 ≤ m) (hB : 2 ≤ B)
    (hE : 2 * Real.log (m : ℝ) / Real.log (B : ℝ) ≤ E) :
    ErrorBudget (stepErr m B) E :=
  ⟨fun k => stepErr_nonneg (by omega) hB k, fun n => ((sum_stepErr_lt hm hB n).trans_le hE).le⟩

theorem two_log_div_log_pow_le {m B K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K) (hB : m ^ K ≤ B) :
    2 * Real.log (m : ℝ) / Real.log (B : ℝ) ≤ 2 / (K : ℝ) := by
  have hmpos : 0 < Real.log (m : ℝ) := log_nat_pos hm
  have hB2 : 2 ≤ B :=
    (show 2 ≤ m ^ K from hm.trans (Nat.le_self_pow (by omega) m)).trans hB
  have hBpos : 0 < Real.log (B : ℝ) := log_nat_pos hB2
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlog : (K : ℝ) * Real.log (m : ℝ) ≤ Real.log (B : ℝ) := by
    have hpow : (0 : ℝ) < ((m ^ K : ℕ) : ℝ) := by
      have : 0 < m ^ K := by positivity
      exact_mod_cast this
    calc (K : ℝ) * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ K) := (Real.log_pow (m : ℝ) K).symm
      _ = Real.log ((m ^ K : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (B : ℝ) := Real.log_le_log hpow (by exact_mod_cast hB)
  rw [div_le_div_iff₀ hBpos hKpos]
  nlinarith

/-! ## Orbit lengths as a pseudo-orbit (inequality (1)) -/

/-- Exact length of a lifted monomial `b^d · ∏_{j ∈ vars} X_j` when `b = B^(2^n)`. -/
theorem length_evalLift {B n : ℕ} (hB : 2 ≤ B) {X : Option σ → ℕ}
    (hunit : X none = B ^ (2 ^ n)) (t : Term σ) :
    length B n ((t.evalLift X : ℕ) : ℝ) = t.eval (lengths B n X) := by
  have hcast : ((t.evalLift X : ℕ) : ℝ) =
      (((B ^ (2 ^ n)) ^ t.const : ℕ) : ℝ) *
        (t.vars.map fun j => (X (some j) : ℝ)).prod := by
    unfold Term.evalLift
    rw [hunit, Nat.cast_mul, Nat.cast_list_prod, List.map_map]
    rfl
  have hpow_pos : (0 : ℝ) < (((B ^ (2 ^ n)) ^ t.const : ℕ) : ℝ) := by
    have : 0 < (B ^ (2 ^ n)) ^ t.const := pow_pos (pow_pos (by omega) _) _
    exact_mod_cast this
  have hprod_nonneg : ∀ r ∈ t.vars.map (fun j => (X (some j) : ℝ)), 0 ≤ r := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    exact Nat.cast_nonneg _
  rw [hcast, length_mul B n hpow_pos.le (List.prod_nonneg hprod_nonneg),
    length_pos hpow_pos, lengthVal_unit_pow hB n t.const,
    length_list_prod B n _ hprod_nonneg, List.map_map]
  rfl

/-- One step of inequality (1): if `F` has at most `m` terms per coordinate, `B ≥ 2`, and
`X none = B^(2^n)`, then the lengths after one step of `F.lift` satisfy
`F_i(x(n)) ≤ x_i(n + 1) ≤ F_i(x(n)) + log_B(m) / 2^n`. -/
theorem lengths_lemma_step (F : Map σ) {m B n : ℕ} (hB : 2 ≤ B) (hm : 1 ≤ m)
    (hcard : ∀ i, (F.terms i).card ≤ m) {X : Option σ → ℕ} (hunit : X none = B ^ (2 ^ n)) :
    PseudoStep F (stepErr m B n) (lengths B n X) (lengths B (n + 1) (F.lift X)) := by
  intro i
  have hsq : lengths B (n + 1) (F.lift X) i =
      length B n ((F.liftStep X (some i) : ℕ) : ℝ) := by
    unfold lengths Map.lift
    rw [Nat.cast_pow, length_sq B n (Nat.cast_nonneg _)]
  rw [hsq]
  have hcast : ((F.liftStep X (some i) : ℕ) : ℝ) =
      ∑ t ∈ F.terms i, ((t.evalLift X : ℕ) : ℝ) := by
    unfold Map.liftStep
    push_cast
    rfl
  rw [hcast]
  have hb := length_sum_bounds hB hm n (F.terms i) (hcard i)
    (fun t => ((t.evalLift X : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
  have hsup : (F.terms i).sup (fun t => length B n ((t.evalLift X : ℕ) : ℝ)) =
      F.eval (lengths B n X) i := by
    unfold Map.eval
    exact Finset.sup_congr rfl fun t _ => length_evalLift hB hunit t
  rwa [hsup] at hb

/-- **Inequality (1) (Section 2):** the lengths `x_i(n) = ℓ_n(X_i(n))` along the orbit of `F.lift`
from any `X0 : Option σ → ℕ` with unit `X0 none = B ≥ 2` form a pseudo-orbit of `F` with errors
`ε_n = log_B(m) / 2^n`. -/
theorem lengths_lemma (F : Map σ) {m B : ℕ} (hB : 2 ≤ B) (hm : 1 ≤ m)
    (hcard : ∀ i, (F.terms i).card ≤ m) {X0 : Option σ → ℕ} (hunit0 : X0 none = B) :
    PseudoOrbit F (stepErr m B) (fun n => lengths B n ((F.lift)^[n] X0)) := by
  intro n
  have hunit : (F.lift)^[n] X0 none = B ^ (2 ^ n) := by
    rw [F.lift_none_iterate, hunit0]
  have hstep := lengths_lemma_step F hB hm hcard hunit
  rwa [← Function.iterate_succ_apply' F.lift n X0] at hstep

/-! ## Example 5: stretching (`F(x) = max(2x, 0)`, lift `X' = (X^2 + 1)^2`) -/

/-- The one-variable max-plus map `F(x) = max(2x, 0)` of Example 5. -/
def stretchMap : Map Unit where
  terms _ := {⟨0, [(), ()]⟩, ⟨0, []⟩}

/-- Starting at `0`, the exact max-plus orbit of `F(x) = max(2x, 0)` stays at `0`. -/
theorem stretchMap_eval_zero : stretchMap.eval (fun _ => 0) () = 0 := by
  simp [stretchMap, Map.eval, Term.eval]

/-- The lift of `F(x) = max(2x, 0)` is `X' = (X^2 + 1)^2`, `b' = b^2`. -/
theorem stretchMap_lift {R : Type} [CommSemiring R] (X : Option Unit → R) :
    stretchMap.lift X (some ()) = (X (some ()) ^ 2 + 1) ^ 2 ∧
      stretchMap.lift X none = X none ^ 2 := by
  have hne : (⟨0, [(), ()]⟩ : Term Unit) ≠ ⟨0, []⟩ := by decide
  constructor
  · simp [stretchMap, Map.lift, Map.liftStep, Finset.sum_pair hne, Term.evalLift, sq]
  · rfl

/-- Start point `X(0) = 1`, `b(0) = B` for Example 5. -/
def stretchStart (B : ℕ) : Option Unit → ℕ
  | none => B
  | some () => 1

/-- For `F(x) = max(2x, 0)` lifted to `X' = (X^2 + 1)^2` from `X(0) = 1`, `X(n)` eventually exceeds
the unit `b(n) = B^(2^n)` for every base `B`. -/
theorem stretch_exceeds_unit (B : ℕ) :
    ∃ n, (stretchMap.lift)^[n] (stretchStart B) none <
      (stretchMap.lift)^[n] (stretchStart B) (some ()) := by
  have hlb : ∀ k, 4 ^ (4 ^ k) ≤ (stretchMap.lift)^[k + 1] (stretchStart B) (some ()) := by
    intro k
    induction k with
    | zero =>
      change 4 ≤ stretchMap.lift (stretchStart B) (some ())
      rw [(stretchMap_lift _).1]
      simp [stretchStart]
    | succ k ih =>
      rw [Function.iterate_succ_apply', (stretchMap_lift _).1]
      have h1 : (stretchMap.lift)^[k + 1] (stretchStart B) (some ()) ^ 4 ≤
          ((stretchMap.lift)^[k + 1] (stretchStart B) (some ()) ^ 2 + 1) ^ 2 := by
        have hstep : (stretchMap.lift)^[k + 1] (stretchStart B) (some ()) ^ 2 ≤
            (stretchMap.lift)^[k + 1] (stretchStart B) (some ()) ^ 2 + 1 := Nat.le_succ _
        calc (stretchMap.lift)^[k + 1] (stretchStart B) (some ()) ^ 4
            = ((stretchMap.lift)^[k + 1] (stretchStart B) (some ()) ^ 2) ^ 2 := by ring
          _ ≤ _ := Nat.pow_le_pow_left hstep 2
      calc 4 ^ (4 ^ (k + 1)) = (4 ^ (4 ^ k)) ^ 4 := by rw [← pow_mul, pow_succ]
        _ ≤ (stretchMap.lift)^[k + 1] (stretchStart B) (some ()) ^ 4 := Nat.pow_le_pow_left ih 4
        _ ≤ _ := h1
  refine ⟨B + 1, ?_⟩
  rw [stretchMap.lift_none_iterate]
  change B ^ (2 ^ (B + 1)) < (stretchMap.lift)^[B + 1] (stretchStart B) (some ())
  have hBlt : B < 2 ^ (2 ^ B) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  have hpow_eq : (2 ^ (2 ^ B)) ^ (2 ^ (B + 1)) = 4 ^ (4 ^ B) := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    congr 1
    rw [pow_succ, show 2 * B = B + B from two_mul B, pow_add]
    ring
  calc B ^ (2 ^ (B + 1))
      < (2 ^ (2 ^ B)) ^ (2 ^ (B + 1)) := Nat.pow_lt_pow_left hBlt (by positivity)
    _ = 4 ^ (4 ^ B) := hpow_eq
    _ ≤ (stretchMap.lift)^[B + 1] (stretchStart B) (some ()) := hlb B

/-- **Example 5 (stretching):** for `F(x) = max(2x, 0)` lifted to `X' = (X^2 + 1)^2` from `X = 1`,
the length `x(n)` exceeds `1` at some step for every base `B ≥ 2`, although the exact max-plus
orbit stays at `0`. -/
theorem stretch_length_gt_one {B : ℕ} (hB : 2 ≤ B) :
    ∃ n, (1 : WithBot ℝ) < lengths B n ((stretchMap.lift)^[n] (stretchStart B)) () := by
  obtain ⟨n, hn⟩ := stretch_exceeds_unit B
  refine ⟨n, ?_⟩
  have hunit : length B n (((stretchMap.lift)^[n] (stretchStart B) none : ℕ) : ℝ) = 1 := by
    rw [stretchMap.lift_none_iterate]
    change length B n ((B ^ (2 ^ n) : ℕ) : ℝ) = 1
    have hpos : (0 : ℝ) < ((B ^ (2 ^ n) : ℕ) : ℝ) := by
      have : 0 < B ^ (2 ^ n) := pow_pos (by omega) _
      exact_mod_cast this
    rw [length_pos hpos]
    simpa using congrArg ((↑) : ℝ → WithBot ℝ) (lengthVal_unit_pow hB n 1)
  rw [← hunit]
  unfold lengths
  rw [length_lt_iff hB n (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast hn

end MaxPlus

end PolynomialPositivity
