import Inputs

/-!
Level 5B Extended3 commands, running the Level 5B Extended2 solver unchanged.

`GuardedPooling.OneInThree.decideCounted` (repository root) runs the affine
contraction first. Only when that gives no verdict does it run the exact
fallback in `GuardedPooling/Unrestricted.lean` (unit propagation, then
branching). `OneInThree.decide_exact` proves the verdict correct for every
input. The second component is the fallback's work counter: 0 means the
exponential branching did not run.
-/

open GuardedPooling

def dimacsLit (l : Lit) : String := if l.2 then s!"{l.1 + 1}" else s!"-{l.1 + 1}"

/-- Byte size of the rows as DIMACS text, the `size` that `OneInThree.solveDimacs` passes. -/
def inputSize (rows : List OneInThree.Triple) : Nat :=
  let n := rows.foldl (fun m r => max m (max r.1.1 (max r.2.1.1 r.2.2.1))) 0 + 1
  (s!"p cnf {n} {rows.length}\n" ++
    String.join (rows.map fun r => s!"{dimacsLit r.1} {dimacsLit r.2.1} {dimacsLit r.2.2} 0\n")).utf8ByteSize

/-- The Level 5B Extended2 decision: (verdict, exponential-fallback work). -/
def extended2Decide (rows : List OneInThree.Triple) : Bool × Nat :=
  OneInThree.decideCounted (inputSize rows) rows

/-- Every input gets a correct verdict. -/
theorem extended2Decide_exact (rows : List OneInThree.Triple) :
    (extended2Decide rows).1 = true ↔ OneInThree.Satisfiable rows := by
  unfold extended2Decide
  rw [OneInThree.decideCounted_result]
  exact OneInThree.decide_exact _ rows

/-- The Extended2 verdict when its exponential fallback did not run, `none` when it ran. -/
def nonSearchVerdict (rows : List OneInThree.Triple) : Option Bool :=
  if (extended2Decide rows).2 == 0 then some (extended2Decide rows).1 else none

theorem nonSearchVerdict_sound (rows : List OneInThree.Triple) (b : Bool)
    (h : nonSearchVerdict rows = some b) : b = true ↔ OneInThree.Satisfiable rows := by
  unfold nonSearchVerdict at h
  split at h
  · have hb : (extended2Decide rows).1 = b := Option.some.inj h
    rw [← hb]
    exact extended2Decide_exact rows
  · contradiction
