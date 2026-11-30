import Main

def extended3NoNone : Bool :=
  fixtures.all fun (_, _, rows, _) => (nonSearchVerdict rows).isSome

#eval extended3NoNone

theorem extended3_fixtures_ne_none :
    ∀ item ∈ fixtures, nonSearchVerdict item.2.2.1 ≠ none := by
  native_decide

#check extended3_fixtures_ne_none

#eval IO.println "Verified: ∀ item ∈ fixtures, nonSearchVerdict item.2.2.1 ≠ none"
