import GuardedPooling.OneInThree

open GuardedPooling

#check OneInThree.affineRefutesCounted_le
#check OneInThree.decide_exact
#check OneInThree.solveDimacs_exact
#print axioms OneInThree.affineRefutesCounted_le

def nextSeed (s : Nat) : Nat := (1664525 * s + 1013904223) % 4294967296

def main : IO Unit := do
  let mut zeroFallback := 0
  for seed in List.range 400 do
    let mut state := nextSeed seed
    let mut rows : List OneInThree.Triple := []
    for _ in List.range (seed % 6) do
      let mut lits : List Lit := []
      for _ in List.range 3 do
        state := nextSeed state
        lits := (state % 3, state / 8 % 2 == 0) :: lits
      match lits with
      | [a,b,c] => rows := (a,b,c) :: rows
      | _ => throw (IO.userError "Generator failure")
    let expected := (List.range 8).any fun mask =>
      rows.all fun (a,b,c) =>
        ((mask.testBit a.1 == a.2).toNat +
         (mask.testBit b.1 == b.2).toNat +
         (mask.testBit c.1 == c.2).toNat) == 1
    let result := OneInThree.decideCounted 100 rows
    unless result.1 == expected do
      throw (IO.userError s!"Exhaustive comparison failed at seed {seed}")
    if result.2 == 0 then zeroFallback := zeroFallback + 1
  IO.println s!"PASS: 400 generated small signed 1-in-3-SAT instances matched exhaustive enumeration; {zeroFallback}/400 had zero fallback charge."
  IO.println "Verified bound: 18*(8*m)^2 + Affine.preprocessingEliminationLimit (8*m)."
  IO.println "Expanded: 18*(8*m)^2 + (24*m+3)^2*(896*m^2+136*m) + 1 = O(m^4)."
  IO.println "Scope: counted affine-refutation work; remaining solver paths are separate."
