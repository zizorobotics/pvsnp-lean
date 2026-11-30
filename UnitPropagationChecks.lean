import GuardedPooling.Unrestricted

open GuardedPooling

/-- Run with `lake env lean --run UnitPropagationChecks.lean`. -/
def exhaustive (f : CNF) : Bool :=
  (Frontier.assignments (Frontier.vars f).eraseDups).any fun a =>
    modelCheck (Frontier.asEnv a) f

def nextSeed (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

def randomFormula (seed : Nat) : CNF := Id.run do
  let n := seed % 7 + 1
  let mut state := nextSeed seed
  let count := state % 18
  let mut rows := []
  for _ in List.range count do
    state := nextSeed state
    let width := state % 5
    let mut row := []
    for _ in List.range width do
      state := nextSeed state
      let x := (state / 8) % n
      state := nextSeed state
      row := (x, state % 2 == 0) :: row
    rows := row :: rows
  return rows

def checkFormula (f : CNF) : IO Unit := do
  let expected := exhaustive f
  let run := Unrestricted.decideCNFCounted f
  unless run.1 == expected do
    throw (IO.userError "Exact search disagrees with exhaustive enumeration")
  unless (Unrestricted.decideCNF f).result == run.1 do
    throw (IO.userError "Counted and uncounted search disagree")
  for fuel in [0, 1, 2, (Frontier.vars f).eraseDups.length] do
    let g := Unrestricted.propagateUnits fuel f
    unless exhaustive g == expected && g.length <= f.length do
      throw (IO.userError "Propagation changed satisfiability or increased clause count")

def main : IO Unit := do
  let clauses : CNF := [[], [(0,false)], [(0,true)], [(1,false)], [(1,true)],
    [(0,false),(1,false)], [(0,false),(1,true)],
    [(0,true),(1,false)], [(0,true),(1,true)]]
  for mask in List.range 512 do
    let f := (clauses.zipIdx.filter fun pair => mask.testBit pair.2).map Prod.fst
    checkFormula f
  for seed in List.range 1000 do
    checkFormula (randomFormula seed)
  let chain : CNF := [[(2,true)], [(2,false),(1,true)], [(1,false),(0,true)], [(0,false)]]
  checkFormula chain
  checkFormula [[(0,true),(0,true)], [(0,false)]]
  checkFormula [[(0,true),(0,false)]]
  IO.println "PASS: 1515 formulas matched exhaustive enumeration; propagation and both search variants agree."
