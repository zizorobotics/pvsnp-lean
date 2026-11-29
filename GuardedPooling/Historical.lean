namespace GuardedPooling.Historical

/-- Solver Three's closed-case records from the original project.
    The Lean executable audits the archived verdict pairs. It does not replay the old solver. -/
structure Record where
  name : String
  fresh : Bool
  expectedSat : Bool
  reportedSat : Bool

def sourceCommit : String := "a0e96254422cc4326465ca7b14d8fb70d3dc65af"

def records : List Record := [
  ⟨"chain_even-16-0", false, true, true⟩,
  ⟨"chain_even-32-0", false, true, true⟩,
  ⟨"chain_even-64-0", false, true, true⟩,
  ⟨"chain_even-128-0", false, true, true⟩,
  ⟨"chain_odd-16-0", false, false, false⟩,
  ⟨"chain_odd-32-0", false, false, false⟩,
  ⟨"chain_odd-64-0", false, false, false⟩,
  ⟨"chain_odd-128-0", false, false, false⟩,
  ⟨"grid_even-3-0", false, true, true⟩,
  ⟨"grid_even-4-0", false, true, true⟩,
  ⟨"grid_even-5-0", false, true, true⟩,
  ⟨"grid_even-6-0", false, true, true⟩,
  ⟨"grid_even-7-0", false, true, true⟩,
  ⟨"grid_even-8-0", false, true, true⟩,
  ⟨"grid_odd-3-0", false, false, false⟩,
  ⟨"grid_odd-4-0", false, false, false⟩,
  ⟨"grid_odd-5-0", false, false, false⟩,
  ⟨"grid_odd-6-0", false, false, false⟩,
  ⟨"grid_odd-7-0", false, false, false⟩,
  ⟨"grid_odd-8-0", false, false, false⟩,
  ⟨"random3-12-17", false, true, true⟩,
  ⟨"random3-12-29", false, true, true⟩,
  ⟨"random3-12-43", false, true, true⟩,
  ⟨"random3-12-59", false, true, true⟩,
  ⟨"random3-12-71", false, false, false⟩,
  ⟨"random3-20-17", false, false, false⟩,
  ⟨"random3-20-29", false, true, true⟩,
  ⟨"random3-20-43", false, false, false⟩,
  ⟨"random3-20-59", false, true, true⟩,
  ⟨"random3-20-71", false, true, true⟩,
  ⟨"random3-24-17", false, true, true⟩,
  ⟨"random3-24-29", false, true, true⟩,
  ⟨"random3-24-43", false, true, true⟩,
  ⟨"random3-24-59", false, true, true⟩,
  ⟨"random3-24-71", false, false, false⟩,
  ⟨"random3-32-17", false, false, false⟩,
  ⟨"random3-32-29", false, true, true⟩,
  ⟨"random3-32-43", false, true, true⟩,
  ⟨"random3-32-59", false, true, true⟩,
  ⟨"random3-32-71", false, false, false⟩,
  ⟨"random3-48-17", false, false, false⟩,
  ⟨"random3-48-29", false, true, true⟩,
  ⟨"random3-48-43", false, false, false⟩,
  ⟨"random3-48-59", false, false, false⟩,
  ⟨"random3-48-71", false, false, false⟩,
  ⟨"random3-64-17", false, true, true⟩,
  ⟨"random3-64-29", false, true, true⟩,
  ⟨"random3-64-43", false, false, false⟩,
  ⟨"random3-64-59", false, false, false⟩,
  ⟨"random3-64-71", false, true, true⟩,
  ⟨"random3-80-17", false, false, false⟩,
  ⟨"random3-80-29", false, false, false⟩,
  ⟨"random3-80-43", false, false, false⟩,
  ⟨"random3-80-59", false, true, true⟩,
  ⟨"random3-80-71", false, false, false⟩,
  ⟨"random3-96-17", false, false, false⟩,
  ⟨"random3-96-29", false, false, false⟩,
  ⟨"random3-96-43", false, false, false⟩,
  ⟨"random3-96-59", false, false, false⟩,
  ⟨"random3-96-71", false, false, false⟩,
  ⟨"fresh-96-211", true, false, false⟩,
  ⟨"fresh-96-223", true, true, true⟩,
  ⟨"fresh-96-227", true, true, true⟩,
  ⟨"fresh-96-229", true, true, true⟩,
  ⟨"fresh-96-233", true, true, true⟩,
  ⟨"fresh-128-211", true, true, true⟩,
  ⟨"fresh-128-223", true, true, true⟩,
  ⟨"fresh-128-227", true, true, true⟩,
  ⟨"fresh-128-229", true, false, false⟩,
  ⟨"fresh-128-233", true, true, true⟩,
  ⟨"fresh-160-211", true, false, false⟩,
  ⟨"fresh-160-223", true, false, false⟩,
  ⟨"fresh-160-227", true, true, true⟩,
  ⟨"fresh-160-229", true, false, false⟩,
  ⟨"fresh-160-233", true, false, false⟩
]

def agreed (rs : List Record) : Nat :=
  (rs.filter fun r => r.expectedSat == r.reportedSat).length

def fresh : List Record := records.filter (·.fresh)
def reportedSat : Nat := (records.filter (·.reportedSat)).length

theorem all_agreed : agreed records = 75 ∧ records.length = 75 := by decide
theorem fresh_agreed : agreed fresh = 15 ∧ fresh.length = 15 := by decide
theorem verdict_counts : reportedSat = 38 ∧ records.length - reportedSat = 37 := by decide

end GuardedPooling.Historical

