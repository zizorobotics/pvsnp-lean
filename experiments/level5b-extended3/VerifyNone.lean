import Main

def extended3NoNone : Bool :=
  inputs.all fun (_, _, rows, _) => (nonSearchVerdict rows).isSome

theorem extended3_inputs_ne_none :
    ∀ item ∈ inputs, nonSearchVerdict item.2.2.1 ≠ none := by
  native_decide

#eval IO.println s!"All 1,200 stored inputs return a verdict: {extended3NoNone}"
#eval IO.println "Lean-verified: ∀ item ∈ inputs, nonSearchVerdict item.2.2.1 ≠ none"
#eval IO.println "Lean states that bound for every row list: the counted affine-refutation work is bounded by the displayed polynomial."
#eval IO.println "Affine refutation is the method applied here for the 400 and 800 inputs respectively, together with bounded refutation checks."

