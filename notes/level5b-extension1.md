# Level 5B Extension1: Ordinary Random 3-SAT Support via Lean-Verified Unit Propagation

Supporting implementation and verification note, 30 November 2026.

## Implementation

The existing Lean solver now propagates unit clauses before each exact search step. A unit clause forces its literal. Satisfied clauses are removed and the opposite literal is removed from remaining clauses. The process repeats within the current variable-count fuel bound. If fuel runs out, the equivalent residual formula is passed to exact search.

This is a generic transformation of the input CNF. No benchmark-specific recognizer, planted assignment, or injected contradiction was added. The existing frontier cap was retained.

Source: [Unrestricted.lean](../GuardedPooling/Unrestricted.lean).

## Lean verification

- `propagateUnits_exact` proves satisfiability equivalence for every finite CNF and every fuel value.
- `propagateUnits_length_le` proves that propagation does not increase the clause count.
- `propagationScanBudget_le` bounds reserved clause-list scans by `(2 * fuel + 1) * m`, where `m` is the initial clause count. Literal visits and their bit costs are separate.
- `decideCNF` retains its exact SAT/UNSAT specification.
- `decideCNFCounted_result` proves that counted search returns the same verdict as uncounted search. The search accounting now includes a conservative allowance for propagation.

The updated proofs contain no `sorry` or new axiom declarations. The new proof checks use the standard Lean foundational axioms.

## Random-instance generation

The benchmarks use 60 variables and 258 clauses, generated with Python's pseudorandom generator and seeds 601 through 613. Each clause samples three distinct variables and independently chooses each literal's sign. Duplicate signed clauses are rejected. All 60 variables occur in each saved instance. No solution or algebraic structure is planted, and no fixed contradictory core is inserted. Seeds and fixtures make the experiments reproducible; these are samples from a random distribution, rather than an exhaustive test of 60-variable formulas.

## Results

The original three ordinary 3-SAT cases each exceeded the previous 30-second timeout. With unit propagation, the published-source validation run gave these median wall times over three repetitions, including executable startup and all preprocessing:

| Seed | Verdict | Previous run | Updated median |
| --- | --- | --- | --- |
| 601 | UNSAT | Timed out at 30 seconds | 0.288 seconds |
| 602 | UNSAT | Timed out at 30 seconds | 0.537 seconds |
| 603 | UNSAT | Timed out at 30 seconds | 0.136 seconds |

Ten further random instances, seeds 604 through 613, also passed. Across the 13 distinct instances, six were SAT and seven UNSAT. All verdicts matched independent SymPy `dpll2` checks. The original three cases were rerun three times each; the additional ten cases were run once each. Raw times, verdicts, executable SHA-256, and input SHA-256 hashes are in [results.json](../benchmarks/level5b-extension1/results.json).

An additional 1,515 small-formula checks matched exhaustive assignment enumeration. They cover all 512 subsets of the nine canonical, non-tautological clauses on two variables, 1,000 generated formulas with up to seven variables, and three targeted cases. They check satisfiability preservation with several fuel values and agreement between counted search, uncounted search, and exhaustive enumeration.

A fresh build using the existing GitHub sources plus this extension passed all 40 build jobs and the regression checks. No other locally developed solver extensions are required.

These measurements establish performance on the tested instances. Exact branching remains available, and this extension does not establish polynomial worst-case runtime for arbitrary 3-SAT.

## Reproduce

Use the repository's pinned Lean toolchain. From the repository root:

```sh
lake build
lake env lean --run UnitPropagationChecks.lean
lake exe guarded-pooling --3sat benchmarks/level5b-extension1/3sat-m258-seed601.cnf
python benchmarks/level5b-extension1/run.py
```

The benchmark runner checks every fixture against the seeded generator and checks the solver's verdict against independently checked reference results. For a fresh independent oracle comparison, install SymPy in your Python environment and run:

```sh
python benchmarks/level5b-extension1/run.py --oracle
```

The runner writes `extension1-results.json` in the current directory. An executable path and output path can be supplied using `--exe` and `--output`. Timing varies with hardware and system load.

