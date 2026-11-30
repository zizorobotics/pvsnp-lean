# Level 5B Extended3 commands

This folder keeps the commands from the Level 5B Extended3 post working. The repository itself runs Level 5B Extended2. The original Extended3 code is on the branch `backup/level5b-extended3`.

The folder contains no solver of its own. It builds the Level 5B Extended2 solver from the repository root, unchanged (`GuardedPooling.OneInThree.decideCounted`). That solver runs the affine contraction first. Only when that gives no verdict does it run the exact fallback in `GuardedPooling/Unrestricted.lean`: unit propagation, then branching.

## Run

```sh
git clone https://github.com/zizorobotics/pvsnp-lean.git
cd pvsnp-lean/experiments/level5b-extended3
lake build
lake exe noFallbackCheck
lake env lean BoundChecks.lean
lake env lean VerifyNone.lean
```

## What each command shows

`lake exe noFallbackCheck` runs the 1,200 stored inputs (`Inputs.lean`: 400 Extended2 cases and 800 additional cases) through the solver. It reports how many were decided correctly without the exponential fallback, and exits with an error on a wrong verdict.

`lake env lean BoundChecks.lean` checks `OneInThree.affineRefutesCounted_le`, the O(m^4) bound on counted affine-refutation work. It also shows the separate bound on the branching fallback, `Unrestricted.decideCNFCounted_le`: (2^(n+1) - 1) * (1 + (2n + 4) * clauses) for n variables.

`lake env lean VerifyNone.lean` checks two theorems, then prints `true`:
- `extended3_inputs_ne_none`: ∀ item ∈ inputs, `nonSearchVerdict item.2.2.1 ≠ none`. Here `nonSearchVerdict` is the Extended2 verdict when the exponential fallback did not run.
- `extended3_inputs_correct`: every verdict matches the stored answer.

## Scope

`extended2Decide_exact` (from `OneInThree.decide_exact`) proves the solver's verdict correct for every input. The two `VerifyNone.lean` theorems are proved with `native_decide` over exactly the 1,200 stored inputs. They say nothing about other inputs. All 1,200 are decided without the exponential fallback; other inputs can need it, and its worst case is the exponential bound above.
