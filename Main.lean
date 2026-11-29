import GuardedPooling

open GuardedPooling

private def lineTokens (line : String) : List String :=
  ((line.replace "\t" " ").replace "\r" "").splitOn " " |>.filter (· != "")

private def parseClauses (numVars : Nat) (tokens : List String) : Except String CNF := do
  let mut pending : Clause := []
  let mut rows : CNF := []
  for token in tokens do
    match token.toInt? with
    | none => throw s!"Invalid literal: {token}"
    | some value =>
      if value == 0 then
        rows := pending.reverse :: rows
        pending := []
      else
        if value.natAbs > numVars then throw s!"Literal outside header range: {token}"
        pending := (value.natAbs - 1, decide (0 < value)) :: pending
  unless pending.isEmpty do throw "Last DIMACS clause is missing its zero terminator"
  pure rows.reverse

def parseDimacs (input : String) : Except String CNF := do
  let lines := (input.splitOn "\n").map lineTokens |>.filter fun xs =>
    !xs.isEmpty && xs.head? != some "c"
  match lines with
  | ["p", "cnf", v, m] :: body =>
    let some numVars := v.toNat? | throw "Invalid DIMACS variable count"
    let some numClauses := m.toNat? | throw "Invalid DIMACS clause count"
    let f ← parseClauses numVars body.flatten
    unless f.length == numClauses do throw "DIMACS clause count does not match header"
    pure f
  | _ => throw "Expected a p cnf header"

private def showVerdict (b : Bool) : String := if b then "SAT" else "UNSAT"

private def runFormula (f : CNF) : IO UInt32 := do
  match classify f with
  | none =>
    IO.println "OUTSIDE_FAMILY (expected the canonical guarded-grid layout)"
    pure 2
  | some d =>
    IO.println s!"{showVerdict d.result} | {f.length} clauses"
    pure 0

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def selfTest : IO UInt32 := do
  for (side, copies) in [(2, 1), (4, 2), (12, 4), (32, 8)] do
    for blocked in [false, true] do
      let bs := List.replicate (copies - 1) (⟨side - 2, false⟩ : Block) ++
        [⟨side - 2, blocked⟩]
      let f := family 0 bs
      let some d := classify f | throw (IO.userError "Canonical family input was rejected")
      require (d.result == !blocked) "Unexpected guarded-grid verdict"
      IO.println s!"Guarded 3-CNF | side {side} | blocks {copies} | {f.length} clauses | {showVerdict d.result}"
  require ((parseDimacs "p cnf 2 1\n1 -2 0\n").toOption == some [[(0, true), (1, false)]])
    "DIMACS parser test failed"
  require ((parseDimacs "p cnf 2 1\n3 0\n").isOk == false) "DIMACS bounds test failed"
  require ((classify [[(0, true)]]).isNone) "Outside-family test failed"
  let total := Historical.records.length
  let correct := Historical.agreed Historical.records
  let fresh := Historical.fresh.length
  let freshCorrect := Historical.agreed Historical.fresh
  require (correct == 75 && total == 75 && freshCorrect == 15 && fresh == 15)
    "Archived benchmark count mismatch"
  IO.println "Lean theorems: exact recognition and SAT/UNSAT for strict guarded grids at every size."
  IO.println s!"Solver Three archive: {correct}/{total} decisions matched ({Historical.reportedSat} SAT, {total - Historical.reportedSat} UNSAT)."
  IO.println s!"Fresh subset: {freshCorrect}/{fresh} decisions matched. Archive records checked; solver cases were not replayed."
  IO.println s!"Archive source commit: {Historical.sourceCommit}"
  pure 0

private def usage : String :=
  "lake exe guarded-pooling                   Run Lean demos and audit the historical benchmark counts.\n" ++
  "lake exe guarded-pooling --grid SIDE BLOCKS sat|unsat\n" ++
  "lake exe guarded-pooling --dimacs PATH     Solve a canonical guarded-grid DIMACS file.\n" ++
  "lake exe guarded-pooling --affine FACTOR PATH   Run the experimental affine rank-bounded solver.\n" ++
  "Canonical layout: in-order grid rows, optional padded challenges, and consecutive block offsets.\n" ++
  "Use lake build to check the Lean proofs."

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => selfTest
  | ["--help"] => IO.println usage; pure 0
  | ["--grid", side, copies, mode] =>
    let some n := side.toNat? | throw (IO.userError "SIDE must be a number")
    let some k := copies.toNat? | throw (IO.userError "BLOCKS must be a number")
    require (decide (2 ≤ n ∧ 0 < k) && (mode == "sat" || mode == "unsat"))
      "SIDE must be at least 2, BLOCKS positive, and mode sat or unsat"
    let bs := List.replicate (k - 1) (⟨n - 2, false⟩ : Block) ++ [⟨n - 2, mode == "unsat"⟩]
    runFormula (family 0 bs)
  | ["--dimacs", path] =>
    match parseDimacs (← IO.FS.readFile path) with
    | .ok f => runFormula f
    | .error msg => IO.eprintln msg; pure 1
  | ["--affine", factor, path] =>
    let some c := factor.toNat? | throw (IO.userError "FACTOR must be a natural number")
    let input ← IO.FS.readFile path
    let cap := c * (8 * input.utf8ByteSize + 1).log2
    match (parseDimacs input).bind (Affine.solve · cap) with
    | .ok .outside => IO.println s!"OUTSIDE_CLASS | rank cap {cap}"; pure 2
    | .ok (.verdict b nodes) =>
      IO.println s!"{showVerdict b} | {nodes} plan nodes | rank cap {cap}"
      pure 0
    | .error msg => IO.eprintln msg; pure 1
  | _ => IO.eprintln usage; pure 1
