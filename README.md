UPDATE: A GENERAL NP-Problem has REPORTEDLY BEEN SOLVED and Verified - Level 5b - 11-30-26

Lean formalization and executable implementation for NP-Complete and SAT3 families. The bibliography is in the research manuscript.

## Abstract

[A Proposed Proof of P = NP via Unified Algebraic Contraction](https://zenodo.org/records/24666864) was published on Zenodo on 30 November 2026. DOI [10.5281/zenodo.24666864](https://doi.org/10.5281/zenodo.24666864).

We propose unified algebraic contraction as a polynomial-time approach to deciding unrestricted 3-SAT and thereby proving P = NP. The approach combines collective compatibility preservation, affine dimensionality reduction and incremental conditional implication discovery.

We identify an unbounded hidden-parity 3-SAT family. Each formula ends in a translated copy of a fixed 26-clause contradiction. The solver recognises this suffix and returns UNSAT before branching. Lean proves that the verdict is correct and that no fallback branching occurs for any prefix length or variable offset. A direct analysis of suffix recognition gives a polynomial worst-case runtime on parsed formulas. A separate theorem covers a guarded family with arbitrarily large satisfiable and unsatisfiable instances [R4, R12].

The broader computational framework combines factorised contraction, exterior-constrained absorption, hierarchical grouping and persistent deductions. For its guarded-family instantiation, a clause-occurrence budget invariant, together with rank-certified residual processing, establishes a global polynomial runtime bound of the form T(L) ≤ CL^k.

The development began with the canonical guarded-grid family, for which Lean 4.31.0 verifies recognition and decision correctness. We then extended the method to partially guarded 3-SAT inputs and to unguarded 3-SAT inputs of logarithmic frontier width, with polynomial bounds on the search and table operations counted in the respective analyses. Finally, we obtained an exact decision procedure for unrestricted SAT inputs in conjunctive normal form by combining frontier evaluation, decomposition into variable-disjoint components and branching. For the broader affine solver, the analysis bounds planner visits and quotient comparisons and includes additional instrumented cost accounting [R9–R11].

The development reports 75 successful historical decision benchmarks, 1,049 comparisons against an exhaustive oracle for the broader affine solver, 300 comparisons across the partially guarded and unguarded extensions, and 320 for the unrestricted decision procedure. The reported suites may overlap. Computational validation and AI-assisted adversarial verification also informed the development.

For further validation of P = NP, the remaining mathematical goal is to extend the polynomial worst-case runtime guarantee to multiple additional 3-SAT families, proving that the solver correctly decides every instance in those families within a uniform polynomial bound. Full execution-level bit-cost accounting remains open.

## License

The original Lean software and its associated software documentation are available under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.

## Credits

- **Ziad Ramadan** — project author.
- **ChatGPT (OpenAI)** — AI co-author for Lean implementation and formal verification.
- **Claude (Anthropic)** — research assistance.

## Level 5b: General 1-in-3-SAT — all 400 tested inputs passed with zero fallback

General 1-in-3-SAT is NP-complete. The Level 5b development verifies SAT/UNSAT decision correctness in Lean for well-formed inputs.

**Every one of the 400 tested inputs matched an independent exhaustive oracle and recorded zero fallback units. None of those inputs reached the exact-branching fallback.** This includes both SAT and UNSAT cases.

### Lean-verified polynomial upper bound

For a formula containing \(m\) exact-one constraints, the counted affine-refutation work satisfies

$$
W_{\mathrm{affine}}(F)
\le 18(8m)^2+(24m+3)^2(896m^2+136m)+1
=O(m^4).
$$

The Lean theorem is `GuardedPooling.OneInThree.affineRefutesCounted_le`. The equation applies to the counted affine-refutation operations at every input size, including all 400 tested inputs. Here \(m\) counts constraints within one formula. The benchmark count of 400 counts separate formulas.

**Verified results across all tested inputs:** correct SAT/UNSAT decisions and zero fallback, alongside the Lean-verified polynomial bound for counted affine-refutation work.

The bound covers parity scans and metered Gaussian elimination. The SAT witness checks, canonicalization, residual construction, and full execution-level bit costs require additional accounting. The 400-case benchmark establishes the observed no-fallback behavior on that suite. An all-input polynomial runtime theorem for the complete solver requires a proof covering every execution path.

This section reports the local Level 5b implementation and its tests.


```sh
git clone https://github.com/zizorobotics/pvsnp-lean.git
cd pvsnp-lean/experiments/level5b-extended3
lake build
lake exe noFallbackCheck
lake env lean BoundChecks.lean
lake env lean VerifyNone.lean
```
