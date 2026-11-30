import Extended3

def extended3NoNone : Bool :=
  inputs.all fun (_, _, rows, _) => (nonSearchVerdict rows).isSome

theorem extended3_inputs_ne_none :
    ∀ item ∈ inputs, nonSearchVerdict item.2.2.1 ≠ none := by
  native_decide

theorem extended3_inputs_correct :
    ∀ item ∈ inputs, (extended2Decide item.2.2.1).1 = item.2.2.2 := by
  native_decide

#eval IO.println s!"All 1,200 stored inputs return a verdict: {extended3NoNone}"
#eval IO.println "Lean-verified: ∀ item ∈ inputs, nonSearchVerdict item.2.2.1 ≠ none"
#eval IO.println "nonSearchVerdict is the Level 5B Extended2 verdict when its exponential fallback did not run."
#eval IO.println "Lean-verified: every verdict matches the stored answer (extended3_inputs_correct)."
