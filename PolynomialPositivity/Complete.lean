module

public import PolynomialPositivity.Undecidable

/-!
# Completeness in the arithmetical hierarchy

This file formalizes the completeness statements of the corollary of the paper:

* `Sigma01Complete`, `Pi01Complete`: Σ⁰₁-completeness and Π⁰₁-completeness via many-one
  reducibility (`≤₀`);
* primitive recursive arithmetic and order on `ℤ`, evaluation and orbits of integer polynomial
  maps, and the general upper bound `rePred_exists_polyOrbit`;
* `rePred_manyOneReducible_cm_halts`: every recursively enumerable predicate on `ℕ` many-one
  reduces to halting of the universal two-counter machine;
* `exists_polynomial_map_reach_sigma01_complete`: Comparison for a fixed homogeneous degree-12
  polynomial map with coefficients in `{0, 1, 2}` is Σ⁰₁-complete;
* `exists_polynomial_map_loop_halting_sigma01_complete`: loop halting for a fixed homogeneous
  degree-12 polynomial map with coefficients in `{0, 1, 2}` is Σ⁰₁-complete;
* `exists_polynomial_map_positivity_pi01_complete`: Positivity for a fixed homogeneous degree-12
  polynomial map is Π⁰₁-complete.
-/

@[expose] public section

namespace PolynomialPositivity

open FsubGhelli

/-! ## Σ⁰₁-completeness and Π⁰₁-completeness -/

/-- `p` is Σ⁰₁-complete: it is recursively enumerable, and every recursively enumerable
predicate on `ℕ` many-one reduces to it. -/
def Sigma01Complete {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  REPred p ∧ ∀ q : ℕ → Prop, REPred q → q ≤₀ p

/-- `p` is Π⁰₁-complete: its complement is Σ⁰₁-complete. -/
def Pi01Complete {α : Type} [Primcodable α] (p : α → Prop) : Prop :=
  Sigma01Complete fun a => ¬ p a

/-! ## Primitive recursive arithmetic and order on `ℤ` -/

/-- The equivalence `ℤ ≃ ℕ ⊕ ℕ` (`Int.ofNat` / `Int.negSucc`) is primitive recursive. -/
theorem primrec_intEquivNatSumNat : Primrec Equiv.intEquivNatSumNat :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => by cases z <;> rfl)

/-- The inverse equivalence `ℕ ⊕ ℕ ≃ ℤ` is primitive recursive. -/
theorem primrec_intEquivNatSumNat_symm : Primrec Equiv.intEquivNatSumNat.symm :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by cases s <;> rfl)

/-- `Int.ofNat : ℕ → ℤ` is primitive recursive. -/
theorem primrec_int_ofNat : Primrec Int.ofNat :=
  primrec_intEquivNatSumNat_symm.comp Primrec.sumInl

/-- `Int.negSucc : ℕ → ℤ` is primitive recursive. -/
theorem primrec_int_negSucc : Primrec Int.negSucc :=
  primrec_intEquivNatSumNat_symm.comp Primrec.sumInr

/-- Case analysis on `ℤ` (`Int.ofNat` vs. `Int.negSucc`) preserves primitive recursiveness. -/
theorem primrec_int_casesOn {α σ : Type} [Primcodable α] [Primcodable σ]
    {f : α → ℤ} {g h : α → ℕ → σ} (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec fun a => Int.casesOn (motive := fun _ => σ) (f a) (g a) (h a) :=
  (Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp hf) hg hh).of_eq fun a => by
    cases f a <;> rfl

/-- Simultaneous case analysis on two integers preserves primitive recursiveness. -/
theorem primrec_int_casesOn₂ {σ : Type} [Primcodable σ]
    {f₀₀ f₀₁ f₁₀ f₁₁ : ℕ → ℕ → σ}
    (h₀₀ : Primrec₂ f₀₀) (h₀₁ : Primrec₂ f₀₁)
    (h₁₀ : Primrec₂ f₁₀) (h₁₁ : Primrec₂ f₁₁) :
    Primrec₂ fun a b : ℤ =>
      Int.casesOn (motive := fun _ => σ) a
        (fun m => Int.casesOn (motive := fun _ => σ) b (f₀₀ m) (f₀₁ m))
        (fun m => Int.casesOn (motive := fun _ => σ) b (f₁₀ m) (f₁₁ m)) :=
  primrec_int_casesOn Primrec.fst
    (primrec_int_casesOn (Primrec.snd.comp Primrec.fst)
      (h₀₀.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (h₀₁.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    (primrec_int_casesOn (Primrec.snd.comp Primrec.fst)
      (h₁₀.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
      (h₁₁.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

/-- Integer subtraction `(m, n) ↦ (m : ℤ) - (n : ℤ)` of natural numbers is primitive recursive. -/
theorem primrec_int_subNat : Primrec₂ fun m n : ℕ => (m : ℤ) - (n : ℤ) := by
  refine (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_int_negSucc.comp (Primrec.nat_sub.comp
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))).of_eq fun ⟨m, n⟩ => ?_
  dsimp only
  by_cases h : n ≤ m
  · rw [ite_eq_left h]; change ((m - n : ℕ) : ℤ) = _; omega
  · rw [ite_eq_right h]; rw [Int.negSucc_eq]; omega

/-- Negation on `ℤ` is primitive recursive. -/
theorem primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  refine (primrec_int_casesOn Primrec.id
    (primrec_int_subNat.comp (Primrec.const 0) Primrec.snd).to₂
    (primrec_int_ofNat.comp (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat m => dsimp only [id]; simp
  | negSucc m => dsimp only [id]; simp [Int.negSucc_eq]

/-- Addition on `ℤ` is primitive recursive. -/
theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_int_casesOn₂
    (primrec_int_ofNat.comp Primrec.nat_add).to₂
    (primrec_int_subNat.comp Primrec.fst (Primrec.succ.comp Primrec.snd)).to₂
    (primrec_int_subNat.comp Primrec.snd (Primrec.succ.comp Primrec.fst)).to₂
    (primrec_int_negSucc.comp (Primrec.succ.comp Primrec.nat_add)).to₂).of_eq fun a b => ?_
  cases a <;> cases b <;> dsimp only <;> simp [Int.negSucc_eq] <;> omega

/-- Multiplication on `ℤ` is primitive recursive. -/
theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_int_casesOn₂
    (primrec_int_ofNat.comp Primrec.nat_mul).to₂
    (primrec_int_neg.comp (primrec_int_ofNat.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp Primrec.snd)))).to₂
    (primrec_int_neg.comp (primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd))).to₂
    (primrec_int_ofNat.comp
      (Primrec.nat_mul.comp
        (Primrec.succ.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))).to₂).of_eq fun a b => ?_
  cases a <;> cases b <;> dsimp only <;> simp [Int.negSucc_eq] <;> ring

/-- The order relation `(· ≤ ·)` on `ℤ` is primitive recursive. -/
theorem primrec_int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) := by
  refine Primrec₂.primrecRel ((primrec_int_casesOn₂
    Primrec.nat_le.decide
    (Primrec.const false).to₂
    (Primrec.const true).to₂
    Primrec.nat_le.swap.decide).of_eq fun a b => ?_)
  cases a <;> cases b <;> dsimp only <;> simp [Int.negSucc_eq, decide_eq_decide] <;> omega

/-- The strict order relation `(· < ·)` on `ℤ` is primitive recursive. -/
theorem primrec_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) :=
  primrec_int_le.swap.not.of_eq fun _ _ => not_le

/-! ## Primitive recursive evaluation and orbits of polynomial maps -/

/-- Projecting a fixed coordinate `i` of a point in `ℤ^k` is primitive recursive. -/
theorem primrec_coord {k : ℕ} (i : Fin k) : Primrec fun x : Fin k → ℤ => x i :=
  Primrec.fin_app.comp Primrec.id (Primrec.const i)

/-- Evaluating a fixed integer multivariate polynomial `p` is primitive recursive in the point. -/
theorem primrec_mvPolynomial_eval {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    Primrec fun x : Fin k → ℤ => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact (Primrec.const a).of_eq fun _ => by simp
  | add p q hp hq =>
    exact (primrec_int_add.comp hp hq).of_eq fun _ => by simp
  | mul_X p i hp =>
    exact (primrec_int_mul.comp hp (primrec_coord i)).of_eq fun _ => by simp

/-- One iteration step `x ↦ G(x)` of an integer polynomial map `G` is primitive recursive. -/
theorem primrec_polyStep {k : ℕ} (G : Fin k → MvPolynomial (Fin k) ℤ) :
    Primrec fun x : Fin k → ℤ => fun v : Fin k => MvPolynomial.eval x (G v) :=
  Primrec.fin_curry.2 (Primrec.fin_curry₁.2 fun v => primrec_mvPolynomial_eval (G v)).swap

/-- The orbit `(x, n) ↦ polyOrbit G x n` of any integer polynomial map `G` is primitive
recursive. -/
theorem primrec_polyOrbit {k : ℕ} (G : Fin k → MvPolynomial (Fin k) ℤ) :
    Primrec₂ fun (x : Fin k → ℤ) (n : ℕ) => polyOrbit G x n :=
  Primrec.nat_iterate Primrec.snd Primrec.fst ((primrec_polyStep G).comp Primrec.snd).to₂

/-! ## General r.e. upper bounds for polynomial orbits -/

/-- Existential projection of a computable binary relation over `ℕ` is recursively enumerable. -/
theorem rePred_exists_of_computablePred {α : Type} [Primcodable α] {R : α → ℕ → Prop}
    (hR : ComputablePred fun p : α × ℕ => R p.1 p.2) :
    REPred fun a => ∃ n, R a n := by
  obtain ⟨hd, hc⟩ := hR
  let : DecidableRel R := fun a n => hd (a, n)
  let p : α → ℕ →. Bool := fun a n => Part.some (decide (R a n))
  have hpart : Partrec fun a : α => Nat.rfind (p a) := Partrec.rfind hc.partrec
  refine hpart.dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  exact ⟨fun ⟨n, hn, _⟩ => ⟨n, by simpa [p] using hn⟩,
    fun ⟨n, hn⟩ => ⟨n, by simpa [p] using hn, fun _ => trivial⟩⟩

/-- For any integer polynomial map `G` and any computable property `P` of points in `ℤ^k`,
the predicate "some iterate `G^n(x)` satisfies `P`" is recursively enumerable. -/
theorem rePred_exists_polyOrbit {k : ℕ} (G : Fin k → MvPolynomial (Fin k) ℤ)
    {P : (Fin k → ℤ) → Prop} (hP : ComputablePred P) :
    REPred fun x : Fin k → ℤ => ∃ n, P (polyOrbit G x n) :=
  rePred_exists_of_computablePred (computablePred_comp hP (primrec_polyOrbit G).to_comp)

/-- Comparison (`∃ n, G^n(x)_j < G^n(x)_i`) is recursively enumerable for any integer polynomial
map `G`. -/
theorem rePred_polyOrbit_reach {k : ℕ} (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k) :
    REPred fun x : Fin k → ℤ => ∃ n, polyOrbit G x n j < polyOrbit G x n i :=
  rePred_exists_polyOrbit G (primrec_int_lt.comp (primrec_coord j) (primrec_coord i)).computablePred

/-- Loop halting (`PolyLoopHalts G guard`) is recursively enumerable for any integer polynomial
map `G` and computable guard `guard`. -/
theorem rePred_polyLoopHalts {k : ℕ} (G : Fin k → MvPolynomial (Fin k) ℤ)
    {guard : (Fin k → ℤ) → Prop} (hguard : ComputablePred guard) :
    REPred fun x : Fin k → ℤ => PolyLoopHalts G guard x :=
  (rePred_exists_polyOrbit G hguard.not).of_eq fun x => (polyLoopHalts_iff G guard x).symm

/-- The complement of Positivity (`¬ ∀ n, 0 ≤ G^n(x)_i`) is recursively enumerable for any
integer polynomial map `G`. -/
theorem rePred_not_polyOrbit_positivity {k : ℕ} (G : Fin k → MvPolynomial (Fin k) ℤ)
    (i : Fin k) :
    REPred fun x : Fin k → ℤ => ¬ ∀ n, 0 ≤ polyOrbit G x n i :=
  (rePred_exists_polyOrbit G
    (primrec_int_le.comp (Primrec.const 0) (primrec_coord i)).not.computablePred).of_eq
    fun _ => not_forall.symm

/-! ## Σ⁰₁-hardness of universal two-counter machine halting -/

/-- Every recursively enumerable predicate on `ℕ` many-one reduces to the halting domain of
`Minsky.Universal.uCode`. -/
theorem rePred_manyOneReducible_uCode {q : ℕ → Prop} (hq : REPred q) :
    q ≤₀ fun m : ℕ => (Minsky.Universal.uCode.eval m).Dom := by
  have hnat : Nat.Partrec fun n : ℕ =>
      (Part.assert (q n) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    Partrec.nat_iff.1 (hq.map (Computable.const (0 : ℕ)).to₂)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hnat
  refine ⟨fun n => Nat.pair (Encodable.encode c) n,
    (Primrec₂.natPair.comp (Primrec.const (Encodable.encode c)) Primrec.id).to_comp,
    fun n => ?_⟩
  dsimp only
  rw [Minsky.Universal.uCode_spec, hc]
  exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

/-- The halting domain of `Minsky.Universal.uCode` many-one reduces to halting of the universal
two-counter machine `Minsky.Universal.M_u`. -/
theorem uCode_manyOneReducible_cm_halts :
    (fun m : ℕ => (Minsky.Universal.uCode.eval m).Dom) ≤₀
      fun v : ℕ × ℕ => CM.Halts Minsky.Universal.M_u v.1 v.2 :=
  ⟨fun m => (3 ^ m, 0),
    (Primrec.pair ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 3) Primrec.id)
      (Primrec.const 0)).to_comp,
    fun m => (Minsky.Universal.M_u_halts_iff m).symm⟩

/-- Every recursively enumerable predicate on `ℕ` many-one reduces to halting of the universal
two-counter machine `Minsky.Universal.M_u`. -/
theorem rePred_manyOneReducible_cm_halts {q : ℕ → Prop} (hq : REPred q) :
    q ≤₀ fun v : ℕ × ℕ => CM.Halts Minsky.Universal.M_u v.1 v.2 :=
  (rePred_manyOneReducible_uCode hq).trans uCode_manyOneReducible_cm_halts

/-! ## Completeness theorems for the homogeneous degree-12 maps -/

/-- **The corollary, part Comparison (Σ⁰₁-completeness):** there are `k`, a homogeneous degree-12
polynomial map `G` with coefficients in `{0, 1, 2}`, and two coordinates `i`, `j` such that
whether `G^n(X)_j < G^n(X)_i` for some `n` is Σ⁰₁-complete. -/
theorem exists_polynomial_map_reach_sigma01_complete :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1, 2} : Set ℤ)) ∧
      Sigma01Complete fun x : Fin k → ℤ =>
        ∃ n, ((fun y v => MvPolynomial.eval y (G v))^[n] x) j <
          ((fun y v => MvPolynomial.eval y (G v))^[n] x) i :=
  ⟨Fintype.card UHomVar, universalHomFinPoly, homVarEquiv (.T haltLoc), homVarEquiv .Z,
    universalHomFinPoly_isHomogeneous, universalHomFinPoly_coeff_mem,
    rePred_polyOrbit_reach universalHomFinPoly _ _,
    fun _ hq => (rePred_manyOneReducible_cm_halts hq).trans cm_halts_manyOneReducible_hom_reach⟩

/-- **The corollary, part Halting (Σ⁰₁-completeness):** there are `k`, a homogeneous degree-12
polynomial map `G` with coefficients in `{0, 1, 2}`, and two coordinates `i`, `j` such that
whether the loop `while (X_j > X_i) X := G(X)` halts on `X` is Σ⁰₁-complete. -/
theorem exists_polynomial_map_loop_halting_sigma01_complete :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1, 2} : Set ℤ)) ∧
      Sigma01Complete fun x : Fin k → ℤ =>
        PolyLoopHalts G (fun y => y i < y j) x :=
  ⟨Fintype.card UHomVar, universalHomFinPoly, homVarEquiv (.T haltLoc), homVarEquiv .Z,
    universalHomFinPoly_isHomogeneous, universalHomFinPoly_coeff_mem,
    rePred_polyLoopHalts universalHomFinPoly
      (primrec_int_lt.comp (primrec_coord _) (primrec_coord _)).computablePred,
    fun _ hq =>
      (rePred_manyOneReducible_cm_halts hq).trans cm_halts_manyOneReducible_hom_loop_halting⟩

/-- **The corollary, part Positivity (Π⁰₁-completeness):** there are `k`, a homogeneous degree-12
polynomial map `G` over `ℤ`, and a coordinate `i` such that whether `0 ≤ G^n(X)_i` for all `n`
is Π⁰₁-complete. -/
theorem exists_polynomial_map_positivity_pi01_complete :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      Pi01Complete fun x : Fin k → ℤ =>
        ∀ n, 0 ≤ ((fun y v => MvPolynomial.eval y (G v))^[n] x) i :=
  ⟨Fintype.card (Option UHomVar), universalHomDiffFinPoly, homDiffVarEquiv none,
    universalHomDiffFinPoly_isHomogeneous,
    rePred_not_polyOrbit_positivity universalHomDiffFinPoly _,
    fun _ hq =>
      (rePred_manyOneReducible_cm_halts hq).trans cm_halts_manyOneReducible_hom_not_positivity⟩

end PolynomialPositivity
