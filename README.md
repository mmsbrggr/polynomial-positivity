# Positivity Is Undecidable for Polynomial Maps

Lean 4 formalization of the undecidability of the comparison and Positivity problems for integer
polynomial maps.

## Headline statements

All seven undecidability theorems live in `PolynomialPositivity/Undecidable.lean` under the
namespace `PolynomialPositivity`. Their statements use Mathlib definitions only (`MvPolynomial`,
`MvPolynomial.eval`, `totalDegree`, `IsHomogeneous`, `coeff`, `Nat.iterate`, `ComputablePred`).

### Direct lift (degree at most 12, coefficients in `{0, 1, 2}`)

```lean
theorem exists_lengths_map_reach_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).totalDegree ≤ 12) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1, 2} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∃ n, ((fun y v => MvPolynomial.eval y (G v))^[n] x) j <
          ((fun y v => MvPolynomial.eval y (G v))^[n] x) i
```

### Homogeneous degree 12

```lean
theorem exists_polynomial_map_reach_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1, 2} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∃ n, ((fun y v => MvPolynomial.eval y (G v))^[n] x) j <
          ((fun y v => MvPolynomial.eval y (G v))^[n] x) i

theorem exists_polynomial_map_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 ≤ ((fun y v => MvPolynomial.eval y (G v))^[n] x) i

theorem exists_polynomial_map_strict_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 12) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 < ((fun y v => MvPolynomial.eval y (G v))^[n] x) i
```

### Homogeneous degree 2

```lean
theorem exists_quadratic_map_reach_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i j : Fin k),
      (∀ v, (G v).IsHomogeneous 2) ∧
      (∀ v d, (G v).coeff d ∈ ({0, 1} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∃ n, ((fun y v => MvPolynomial.eval y (G v))^[n] x) j <
          ((fun y v => MvPolynomial.eval y (G v))^[n] x) i

theorem exists_quadratic_map_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 2) ∧
      (∀ v d, (G v).coeff d ∈ ({-1, 0, 1} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 ≤ ((fun y v => MvPolynomial.eval y (G v))^[n] x) i

theorem exists_quadratic_map_strict_positivity_undecidable :
    ∃ (k : ℕ) (G : Fin k → MvPolynomial (Fin k) ℤ) (i : Fin k),
      (∀ v, (G v).IsHomogeneous 2) ∧
      (∀ v d, (G v).coeff d ∈ ({-1, 0, 1} : Set ℤ)) ∧
      ¬ ComputablePred fun x : Fin k → ℤ =>
        ∀ n, 0 < ((fun y v => MvPolynomial.eval y (G v))^[n] x) i
```

### Simulation of a two-counter machine (Theorem 1)

In `PolynomialPositivity/Main.lean`, for any two-counter machine `M` with unique `halt` location
`h` and any configuration `c`:

```lean
theorem Machine.halts_iff (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔ ∃ n, M.orbit c n (some .Z) < M.orbit c n (some (.T (.main h)))

theorem Machine.orbit_ne (M : Machine Q) (c : Config Q) (n : ℕ) (q : Q) :
    M.orbit c n (some .Z) ≠ M.orbit c n (some (.T (.main q)))

theorem Machine.halts_iff_eventually (M : Machine Q) (c : Config Q) {h : Q}
    (hh : ∀ q, M.instr q = .halt ↔ q = h) :
    M.Halts c ↔
      ∃ N, ∀ n, N ≤ n → M.orbit c n (some .Z) < M.orbit c n (some (.T (.main h)))
```

## Paper to Lean map

All Lean names below are in the namespace `PolynomialPositivity`.

| Paper statement | Lean name | File |
|---|---|---|
| Theorem 1 (main simulation) | `Machine.halts_iff`, `Machine.orbit_ne`, `Machine.halts_iff_eventually`, `Machine.poly_totalDegree_le`, `Machine.poly_coeff_mem`, `Machine.start_pos` | `PolynomialPositivity/Main.lean` |
| Corollary 2(1) for the lift `G` | `exists_lengths_map_reach_undecidable` | `PolynomialPositivity/Undecidable.lean` |
| Corollary 2(1) (homogeneous, deg 12) | `exists_polynomial_map_reach_undecidable` | `PolynomialPositivity/Undecidable.lean` |
| Corollary 2(2) (Positivity, deg 12) | `exists_polynomial_map_positivity_undecidable` | `PolynomialPositivity/Undecidable.lean` |
| Strict Positivity (Section 4, deg 12) | `exists_polynomial_map_strict_positivity_undecidable` | `PolynomialPositivity/Undecidable.lean` |
| Lemma 3 (lengths lemma) | `MaxPlus.length_sum_bounds`, `MaxPlus.length_sq` | `PolynomialPositivity/Lengths.lean` |
| Definition 4 (max-plus map and lift) | `MaxPlus.Map`, `MaxPlus.Map.lift` | `PolynomialPositivity/MaxPlus.lean` |
| Inequality (1) and pseudo-orbits | `MaxPlus.PseudoOrbit`, `MaxPlus.lengths_lemma`, `MaxPlus.sum_stepErr_lt` | `PolynomialPositivity/Lengths.lean` |
| Example 5 (stretching) | `MaxPlus.stretchMap`, `MaxPlus.stretchMap_eval_zero`, `MaxPlus.stretch_length_gt_one` | `PolynomialPositivity/Lengths.lean` |
| Section 3.1 (normal form compilation) | `Machine.compile`, `Machine.compile_NF`, `Machine.reaches_main_iff`, `Machine.safe` | `PolynomialPositivity/Machine.lean` |
| Definition 6 (map of a machine) | `Prog.maxPlusMap`, `Prog.maxPlusStart` | `PolynomialPositivity/MaxPlusMachine.lean` |
| Proposition 7 (simulation with errors) | `Prog.Invariant`, `Prog.invariant_pseudoOrbit` | `PolynomialPositivity/MaxPlusMachine.lean` |
| Theorem 8 (program simulation) | `Prog.loc_eq_iff`, `Prog.Z_ne_T`, `Prog.poly_totalDegree_le`, `Prog.poly_coeff_mem` | `PolynomialPositivity/MaxPlusMachine.lean` |
| Section 4 (homogeneous maps) | `Prog.H`, `Prog.homPoly`, `Prog.hom_orbit_bridge` | `PolynomialPositivity/Homogeneous.lean` |
| Section 4 (degree two) | `Prog.quadPoly`, `exists_quadratic_map_reach_undecidable`, `exists_quadratic_map_positivity_undecidable`, `exists_quadratic_map_strict_positivity_undecidable` | `PolynomialPositivity/Quadratic.lean`, `PolynomialPositivity/Undecidable.lean` |

## Building

Requires Lean 4.35.0 (pinned in `lean-toolchain`) and Mathlib v4.35.0 (pinned in `lakefile.toml`
and `lake-manifest.json`).

```bash
lake exe cache get
lake build
```

The build completes with zero errors and zero warnings under `linter.mathlibStandardSet`.

## Axioms

Every theorem listed above depends only on Lean's three standard axioms:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, no custom `axiom`, and no `native_decide`.

## Third-party code

The directory `third_party/lambda-computability/` contains twelve files from
[`jiamo/lambda-computability`](https://github.com/jiamo/lambda-computability)
(commit `5474f4f3ff36b73d22cd96af8db49734374cc88d`, Apache License 2.0, see
`third_party/lambda-computability/LICENSE` and `third_party/lambda-computability/README.md`).
They are the exact transitive import closure of `Start/MinskyUndecidable.lean` and provide
`Minsky.Universal.cm_halts_undecidable`, the undecidability of halting for a fixed two-counter
machine derived from Mathlib's `ComputablePred.halting_problem`. `PolynomialPositivity/TwoCounter.lean`
adapts that machine to `PolynomialPositivity.Machine`. None of its definitions appear in the
statements of the headline theorems.
