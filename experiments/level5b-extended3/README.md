# Level 5B Extended3: Reproducible No-Branching Experiment

This isolated Lean project checks the published Extended2 regression cases with exponential branching search removed. It does not import the original `OneInThree` or `Unrestricted` modules. `Unrestricted.lean` is absent from this subproject.

## Execute

From this directory, using the pinned Lean toolchain:

```sh
lake build
lake exe noFallbackCheck
lake env lean BoundChecks.lean
lake env lean VerifyNone.lean
```

Expected executable output:

```text
Extended2: 400/400 decided without fallback.
Additional: 800/800 decided without fallback.
No verdict: 0; wrong verdicts: 0.
No unbounded assignment enumeration or branching fallback is called; local checks use at most 32 assignments per fixed-size scope.
```

The executable exits unsuccessfully on a wrong answer or an undecided fixed test case. The solver function itself returns `none` when its available mechanisms do not decide an input; it never substitutes an assumed verdict.

## What executes

`NoFallbackOneInThree.lean` copies the affine portion of the published module, with the complete decision/fallback section removed. `NoSearchRefuter.lean` retains the existing pure-literal, binary implication, fixed-scope, and resolution-plus-affine refutation checks, together with their soundness proofs. `nonSearchVerdict` uses these checks without recursive SAT branching.

The 400 Extended2 cases all succeed: 399 are settled by the affine phase and one by another bounded precheck. The additional 800 small signed cases also succeed: 798 via the affine phase and two through other prechecks. There are no wrong or missing verdicts in this test set.

Fixed-scope checks still enumerate at most 32 assignments on scopes of at most five variables. This is a constant per checked scope, rather than enumeration of all assignments to the input variables. Frontier table execution, quotient solving, and unrestricted branching are not called by this experiment.

The test runner uses static reference answers computed externally before execution; it does not run an exhaustive oracle. These are the 400 reproducible Extended2 cases, not the separately reported earlier 400-case dataset. The additional cases use seeds 80000–80799, 4–10 variables, and 1–20 constraints; all executable data and reference answers are in `Fixtures.lean`. No instance-specific conditions were added to the solver.

## Polynomial equation and proof scope

`BoundChecks.lean` displays the copied Lean theorem
`GuardedPooling.NoFallbackOneInThree.affineRefutesCounted_le`, other available scan bounds, and `nonSearchVerdict_sound`, including their foundational axiom dependencies.

For `m` exactly-one constraints:

```text
W_affine(m) <= 18*(8*m)^2 + Affine.preprocessingEliminationLimit (8*m)
            = 18*(8*m)^2 + (24*m+3)^2*(896*m^2+136*m) + 1
            = O(m^4).
```

Lean checks the inequality in terms of `preprocessingEliminationLimit`; the expansion follows by substituting its definition. This counter covers affine refutation's parity scans and metered elimination. It is not a complete bit-cost bound for every operation in this experiment. The additional bounded prechecks and representation work have separate accounting.

The no-branching results establish independence from exponential fallback for these tested inputs. They do not prove that this partial decision path settles every general 1-in-3-SAT input. `nonSearchVerdict_sound` proves correctness whenever it returns a verdict; it does not assert that it always returns one.

## Supporting call inspection

After building, Python 3 users can additionally run:

```sh
python audit_calls.py
```

This traverses symbols in the generated C function bodies and checks for reachable unrestricted, frontier-table, or quotient evaluation routines. The inspection records bounded assignment helpers explicitly. This is supporting source inspection, not an independent whole-program proof.

Archived local results are in `non-search-results.json` (affine plus bounded prechecks), `results.json` (affine only), and `call-audit.json`. Runtimes and executable hashes vary by build and hardware; the original combined run took approximately 0.484 seconds including process startup.

The original public solver remains available in the repository root.


## Final fixture check

The final command, `lake env lean VerifyNone.lean`, evaluates the no-`none` check and checks this Lean theorem:

```lean
∀ item ∈ fixtures, nonSearchVerdict item.2.2.1 ≠ none
```

It prints `true`, the theorem's type, and the verified statement. Its domain is exactly the 1,200 Extended3 fixtures. The theorem is not quantified over every possible input list.
