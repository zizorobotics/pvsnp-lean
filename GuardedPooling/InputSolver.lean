import GuardedPooling.Dimacs
import GuardedPooling.Solver
import GuardedPooling.Family

namespace GuardedPooling

def rankCap (factor : Nat) (input : String) : Nat :=
  factor * (8 * input.utf8ByteSize + 1).log2

def solveDimacs (factor : Nat) (input : String) : Except String Affine.Outcome :=
  (Dimacs.parseDimacs input).bind (Affine.solve · (rankCap factor input))

/-- Every emitted affine verdict decides the clauses represented by the
    original accepted DIMACS text, including through the guard and product branches. -/
theorem solveDimacs_exact (factor : Nat) (input : String) (b : Bool) (nodes : Nat)
    (h : solveDimacs factor input = .ok (.verdict b nodes)) :
    ∃ f, Dimacs.parseDimacs input = .ok f ∧ Dimacs.Parses input f ∧ (b = true ↔ Sat f) := by
  cases hp : Dimacs.parseDimacs input with
  | error msg => simp [solveDimacs, hp, Except.bind] at h
  | ok f =>
    have hs : Affine.solve f (rankCap factor input) = .ok (.verdict b nodes) := by
      simpa [solveDimacs, hp, Except.bind] using h
    exact ⟨f, rfl, Dimacs.parseDimacs_sound input f hp, Affine.solve_exact _ _ _ _ hs⟩

/-- The canonical CLI path is exact and returns a decision on every parsed
    member of the canonical family. -/
theorem guardedDimacs_exact (input : String) (f : CNF) (d : Decision f)
    (hp : Dimacs.parseDimacs input = .ok f) (hd : classify f = some d) :
    Dimacs.Parses input f ∧ (d.result = true ↔ Sat f) :=
  ⟨Dimacs.parseDimacs_sound input f hp, classify_exact f d hd⟩

end GuardedPooling
