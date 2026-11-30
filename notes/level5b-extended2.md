# Level 5B Extended2: Signed 1-in-3-SAT and Verified Affine Work Bound

Published extension, 30 November 2026.

This extension adds the general signed 1-in-3-SAT input representation, exact CNF encoding, affine refutation and checked affine witnesses, and a total decision procedure using the existing exact solver when the affine phase returns no verdict. Every input constraint requires exactly one of its three literals to hold. Negative and repeated literals are supported.

## Reproduce

```sh
git clone https://github.com/zizorobotics/pvsnp-lean.git
cd pvsnp-lean
lake build
git grep -n -A 10 affineRefutesCounted_le
git grep -n -A 12 preprocessingEliminationLimit
lake env lean --run Extended2Checks.lean
lake exe guarded-pooling --1in3sat YOUR_INPUT.cnf
```

The last command interprets each DIMACS triple as an exactly-one constraint, rather than an ordinary disjunction. It reports SAT/UNSAT and the reserved fallback charge.

## Checked theorems and equation

- `GuardedPooling.OneInThree.decide_exact`: decision correctness for every finite list of signed triples, including fallback paths.
- `GuardedPooling.OneInThree.solveDimacs_exact`: accepted DIMACS input with triple-shaped clauses is connected to the correct decision.
- `GuardedPooling.OneInThree.affineRefutesCounted_le`: the following bound holds for every input list of triples.

Writing `m = rows.length`:

```text
W_affine(m) <= 18*(8*m)^2 + Affine.preprocessingEliminationLimit (8*m)
            = 18*(8*m)^2 + (24*m+3)^2*(896*m^2+136*m) + 1
            = O(m^4).
```

The inequality is checked by Lean. The expanded polynomial follows by substituting the definition of `preprocessingEliminationLimit`. The check command displays the theorem's full type and foundational axiom dependencies.

The counter covers parity scans and metered Gaussian elimination within affine refutation. It is not a bound for the entire decision procedure: witness testing, other representation and bit costs, and any fallback search require separate accounting. A polynomial bound on running the affine phase on every input does not imply that phase returns a verdict on every input. The existing exact fallback remains available.

## Verification

The published-source configuration built successfully. `Extended2Checks.lean` generates 400 reproducible small signed instances with at most three variables, including repeated literals, and compares the complete decision against direct exhaustive exactly-one evaluation. All 400 matched, and all 400 reported zero fallback charge. These are new executable regression cases, separate from the earlier reported 400-instance benchmark set; this finite result does not establish zero fallback for all inputs.

The seven-variable example previously associated with 909 fallback units also returned UNSAT with zero fallback charge in the native CLI check.

No main README changes are included. The separate, locally tested early-conflict and eliminated-variable search shortcuts are not included in Extended2.
