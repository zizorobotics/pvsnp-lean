import Inputs
import NoSearchRefuter
open GuardedPooling

def nonSearchVerdict (rows : List NoFallbackOneInThree.Triple) : Option Bool :=
  match NoFallbackOneInThree.affineVerdict rows with
  | some b => some b
  | none => if NoSearchRefuter.refutes (NoFallbackOneInThree.encode rows) then some false else none

theorem nonSearchVerdict_sound (rows : List NoFallbackOneInThree.Triple) (b : Bool)
    (h : nonSearchVerdict rows = some b) : b = true ↔ NoFallbackOneInThree.Satisfiable rows := by
  unfold nonSearchVerdict at h
  split at h
  · rename_i v hv
    have he := Option.some.inj h
    subst b
    exact NoFallbackOneInThree.affineVerdict_exact rows v hv
  · split at h
    · rename_i hr
      have he := Option.some.inj h
      subst b
      have hn : ¬ NoFallbackOneInThree.Satisfiable rows := fun hs =>
        NoSearchRefuter.refutes_sound _ hr ((NoFallbackOneInThree.encode_exact rows).mpr hs)
      simp [hn]
    · contradiction

def main : IO UInt32 := do
  let mut initialDone := 0
  let mut extraDone := 0
  let mut unknown := 0
  let mut wrong := 0
  for (group, seed, rows, expected) in inputs do
    match nonSearchVerdict rows with
    | some b =>
      if b != expected then
        wrong := wrong + 1
        IO.println s!"WRONG {group} seed={seed}"
      if group == "Extended2" then initialDone := initialDone + 1
      else extraDone := extraDone + 1
    | none =>
      unknown := unknown + 1
      if unknown <= 12 then IO.println s!"NO_VERDICT {group} seed={seed} constraints={rows.length}"
  IO.println s!"400-input set: {initialDone}/400 correctly decided without exponential branching fallback."
  IO.println s!"800-input set: {extraDone}/800 correctly decided without exponential branching fallback."
  IO.println s!"Undecided inputs: {unknown}; incorrect verdicts: {wrong}."
  IO.println "No unbounded assignment enumeration or branching fallback is called; local checks use at most 32 assignments per fixed-size scope."
  return if wrong == 0 && unknown == 0 then 0 else 1
