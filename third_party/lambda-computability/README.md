# Third-party code: two-counter machines from `lambda-computability`

The twelve files in `Start/` are copied from

    https://github.com/jiamo/lambda-computability
    commit 5474f4f3ff36b73d22cd96af8db49734374cc88d (2026-10-30), directory `Start/`

Licence: Apache License 2.0, see `LICENSE` in this folder. The upstream `NOTICE` file lists
material that upstream adapted from other sources; none of these twelve files is among it.

They are here for one theorem,

    Minsky.Universal.cm_halts_undecidable :
      ¬ ComputablePred (fun ab : ℕ × ℕ => CM.Halts M_u ab.1 ab.2)

the halting problem of one fixed two-counter machine `M_u` is undecidable, as a function of the
two start counters. Upstream derives it from Mathlib's `ComputablePred.halting_problem`: a
universal partial recursive code is compiled to a counter program, to a machine with several
counters and to a machine with two counters (Minsky's Gödel numbering). The twelve files are
the import closure of `Start/MinskyUndecidable.lean`; they import only Mathlib.
`PolynomialPositivity/TwoCounter.lean` and `PolynomialPositivity/Undecidable.lean` use the theorem.

| file | lines | content |
|---|---|---|
| `Start/FsubGhelli.lean` | 226 | defines two-counter machines `CM`, `CM.Step`, `CM.Halts` (and material on F<: that is not used here) |
| `Start/FsubPierce.lean`, `Start/FsubRowing.lean` | 998, 209 | imported by `Minsky.lean` (`progress`; the rest is about F<:) |
| `Start/Minsky.lean` | 570 | machines with k counters to machines with two counters |
| `Start/MinskyProg.lean`, `MinskyProgMacros.lean`, `MinskyMacros.lean`, `MinskyPair.lean`, `MinskyUnpair.lean`, `MinskyCompile.lean` | 1818 | partial recursive codes to counter programs |
| `Start/MinskyUniversal.lean` | 63 | a universal code; its halting problem is undecidable |
| `Start/MinskyUndecidable.lean` | 118 | the theorem |

## Changes to the upstream files

Upstream is pinned to Lean 4.34.0 / Mathlib v4.34.0; this project uses 4.35.0.

1. Every file: the line `module` before the imports, `import` replaced by `public import`, and
   the line `@[expose] public section` after the imports (the module system of Lean 4.35, so
   that the files can be imported by the modules of `PolynomialPositivity` and build without warnings).
2. `Start/MinskyUniversal.lean` (proof of `universal_dom_undecidable`) and
   `Start/MinskyUndecidable.lean` (proof of `cm_halts_undecidable`): the two lines after
   `convert this using 2 with …` are deleted. With Mathlib v4.35.0 `convert` already closes the
   goal there, and the lines fail with "No goals to be solved".

Nothing else is changed. To compare with upstream:

    git clone https://github.com/jiamo/lambda-computability && cd lambda-computability
    git checkout 5474f4f3ff36b73d22cd96af8db49734374cc88d
    diff -r Start <this folder>/Start    # only the twelve files exist here

No definition of this folder occurs in the statements of the final theorems of
`PolynomialPositivity/Undecidable.lean`, so those theorems do not depend on trusting it: Lean checks the whole
chain down to Mathlib's halting problem.
