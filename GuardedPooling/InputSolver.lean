import GuardedPooling.Dimacs
import GuardedPooling.Solver
import GuardedPooling.Family
import GuardedPooling.BitComplexity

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

private theorem preprocessBudget (input : String) (f : CNF) (n : Nat) (rows : Affine.Formula)
    (hp : Dimacs.parseDimacs input = .ok f)
    (he : Affine.preprocess f = .ok (.residual n rows)) :
    Accounting.budget rows ≤ 1 + 8 * input.utf8ByteSize ^ 2 := by
  obtain ⟨hw, hl⟩ := Affine.preprocess_sizes f n rows he
  have hf : f.length ≤ input.utf8ByteSize :=
    Nat.le_trans (Dimacs.length_le_tokenMass f) (Dimacs.tokenMass_le_bytes input f hp)
  have hmass (rs : Affine.Formula) (h : ∀ r ∈ rs, r.length ≤ 3) :
      Accounting.mass rs ≤ 4 * rs.length := by
    induction rs with
    | nil => simp [Accounting.mass]
    | cons row rest ih =>
      have hw := h row (by simp)
      have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      simp only [Accounting.mass, List.length_cons]
      omega
  have hm := hmass rows hw
  have hc := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hf) hf
  have hd := Nat.mul_le_mul_left 4 (Nat.le_trans hl hc)
  have hpow : 4 * (2 * input.utf8ByteSize * input.utf8ByteSize) =
      8 * input.utf8ByteSize ^ 2 := by
    rw [Nat.pow_two]
    change 4 * (2 * input.utf8ByteSize * input.utf8ByteSize) =
      (4 * 2) * (input.utf8ByteSize * input.utf8ByteSize)
    ac_rfl
  rw [hpow] at hd
  unfold Accounting.budget
  omega

/-- A polynomial bound for the complete collection of quotient table
    comparisons in the plan behind a DIMACS verdict. The bound charges
    even a quotient terminal skipped after an earlier evaluator error.
    Preprocessing contradictions do not construct a plan. -/
theorem solveDimacs_quotient_comparisons (factor : Nat) (input : String) (b : Bool) (nodes : Nat)
    (h : solveDimacs factor input = .ok (.verdict b nodes)) :
    ∃ f, Dimacs.parseDimacs input = .ok f ∧
      ((Affine.preprocess f = .ok .contradictory ∧ nodes = 1) ∨
        ∃ n rows plan, Affine.preprocess f = .ok (.residual n rows) ∧
          Affine.runPlan n rows (Accounting.budget rows) plan = .ok (.verdict b nodes) ∧
          Affine.Plan.quotientComparisons plan ≤
            (1 + 8 * input.utf8ByteSize ^ 2) * (16 * (8 * input.utf8ByteSize + 1) ^ (factor * 3))) := by
  cases hp : Dimacs.parseDimacs input with
  | error msg => simp [solveDimacs, hp, Except.bind] at h
  | ok f =>
    have hs : Affine.solve f (rankCap factor input) = .ok (.verdict b nodes) := by
      simpa [solveDimacs, hp, Except.bind] using h
    refine ⟨f, rfl, ?_⟩
    rcases Affine.solve_plan_resources _ _ _ _ hs with ⟨he, _, hn⟩ | ⟨n, rows, p, he, _, hr, hc, hpaid, hroot⟩
    · exact Or.inl ⟨he, hn⟩
    · exact Or.inr ⟨n, rows, p, he, hr,
        p.log_rank_quotientComparisons (8 * input.utf8ByteSize) factor _
          hc hpaid (Nat.le_trans hroot (preprocessBudget input f n rows hp he))⟩

/-- The bound includes runs whose planner rejects or fails, since it
    only requires successful parsing and a residual from preprocessing. -/
theorem solveDimacs_planning_visits (factor : Nat) (input : String) (f : CNF)
    (n : Nat) (rows : Affine.Formula) (hp : Dimacs.parseDimacs input = .ok f)
    (he : Affine.preprocess f = .ok (.residual n rows)) :
    Affine.planningVisits n (rankCap factor input) rows + 1 ≤
      2 * (1 + 8 * input.utf8ByteSize ^ 2) :=
  Nat.le_trans (Affine.planningVisits_bound n (rankCap factor input) rows)
    (Nat.mul_le_mul_left 2 (preprocessBudget input f n rows hp he))

/-- Bound the word width used by affine vector masks in every parsed residual. -/
theorem solveDimacs_residual_dimension (input : String) (f : CNF)
    (n : Nat) (rows : Affine.Formula) (hp : Dimacs.parseDimacs input = .ok f)
    (he : Affine.preprocess f = .ok (.residual n rows)) :
    n ≤ 3 * input.utf8ByteSize :=
  Nat.le_trans (Affine.preprocess_dimension_le f n rows he)
    (Nat.mul_le_mul_left 3 (Nat.le_trans (Dimacs.length_le_tokenMass f)
      (Dimacs.tokenMass_le_bytes input f hp)))

/-- Charge each counted row-key comparison at most one visit per key bit
    plus one end-of-word check. This covers comparison work across all
    quotient terminals of the plan behind a DIMACS verdict. -/
theorem solveDimacs_quotient_comparison_bits (factor : Nat) (input : String)
    (b : Bool) (nodes : Nat) (h : solveDimacs factor input = .ok (.verdict b nodes)) :
    ∃ f, Dimacs.parseDimacs input = .ok f ∧
      ((Affine.preprocess f = .ok .contradictory ∧ nodes = 1) ∨
        ∃ n rows plan, Affine.preprocess f = .ok (.residual n rows) ∧
          Affine.runPlan n rows (Accounting.budget rows) plan = .ok (.verdict b nodes) ∧
          n ≤ 3 * input.utf8ByteSize ∧
          (rankCap factor input + 1) * Affine.Plan.quotientComparisons plan ≤
            ((factor + 1) * (8 * input.utf8ByteSize + 1)) *
              ((1 + 8 * input.utf8ByteSize ^ 2) *
                (16 * (8 * input.utf8ByteSize + 1) ^ (factor * 3)))) := by
  obtain ⟨f, hp, hplan⟩ := solveDimacs_quotient_comparisons factor input b nodes h
  refine ⟨f, hp, ?_⟩
  rcases hplan with hcontr | ⟨n, rows, plan, he, hr, hq⟩
  · exact Or.inl hcontr
  · have hcap : rankCap factor input + 1 ≤ (factor + 1) * (8 * input.utf8ByteSize + 1) := by
      have hlog := Nat.mul_le_mul_left factor (Nat.log2_le_self (8 * input.utf8ByteSize + 1))
      rw [rankCap, Nat.add_mul, Nat.one_mul]
      omega
    exact Or.inr ⟨n, rows, plan, he, hr, solveDimacs_residual_dimension input f n rows hp he,
      Nat.mul_le_mul hcap hq⟩

end GuardedPooling
