import Extended3

def main : IO UInt32 := do
  let mut initialDone := 0
  let mut extraDone := 0
  let mut fallbackUsed := 0
  let mut wrong := 0
  for (group, seed, rows, expected) in inputs do
    let (b, work) := extended2Decide rows
    if b != expected then
      wrong := wrong + 1
      IO.println s!"WRONG {group} seed={seed}"
    if work > 0 then
      fallbackUsed := fallbackUsed + 1
      IO.println s!"FALLBACK {group} seed={seed} work={work}"
    else if b == expected then
      if group == "Extended2" then initialDone := initialDone + 1
      else extraDone := extraDone + 1
  IO.println s!"400-input set: {initialDone}/400 correctly decided without exponential branching fallback."
  IO.println s!"800-input set: {extraDone}/800 correctly decided without exponential branching fallback."
  IO.println s!"Undecided inputs: 0; incorrect verdicts: {wrong}; inputs that needed the exponential fallback: {fallbackUsed}."
  IO.println "Solver: Level 5B Extended2 (repository root), unchanged. It decides every input, falling back to exact branching when the affine phase and bounded checks do not settle it."
  return if wrong == 0 then 0 else 1
