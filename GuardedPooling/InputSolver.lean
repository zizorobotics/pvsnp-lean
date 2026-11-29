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


/-- Execute the normal DIMACS-to-verdict path and retain the charges
    for decimal conversion and affine Gaussian parameterization. -/
def solveDimacsPrefixCounted (factor : Nat) (input : String) : Except String Affine.Outcome × Nat :=
  let parsed := Dimacs.parseDimacsDecimalCounted input
  match parsed.1 with
  | .error msg => (.error msg, parsed.2)
  | .ok f =>
    let affine := Affine.preprocessEliminationCounted f
    (affine.1.bind (Affine.solvePreprocessed (rankCap factor input)), parsed.2 + affine.2)

theorem solveDimacsPrefixCounted_result (factor : Nat) (input : String) :
    (solveDimacsPrefixCounted factor input).1 = solveDimacs factor input := by
  simp only [solveDimacsPrefixCounted, Dimacs.parseDimacsDecimalCounted_result,
    solveDimacs, Affine.preprocessEliminationCounted_result, Affine.solve]
  cases Dimacs.parseDimacs input <;> rfl

theorem solveDimacsPrefixCounted_cost (factor : Nat) (input : String) :
    (solveDimacsPrefixCounted factor input).2 ≤ 352 * (input.utf8ByteSize + 1)^3 +
      Affine.preprocessingEliminationLimit input.utf8ByteSize := by
  have hd := Dimacs.parseDimacsDecimalCounted_cost input
  simp only [solveDimacsPrefixCounted, Dimacs.parseDimacsDecimalCounted_result]
  cases hp : Dimacs.parseDimacs input with
  | error msg =>
    exact Nat.le_trans hd (Nat.le_add_right _ _)
  | ok f =>
    have hm := Nat.le_trans (Dimacs.length_le_tokenMass f) (Dimacs.tokenMass_le_bytes input f hp)
    exact Nat.add_le_add hd (Nat.le_trans (Affine.preprocessEliminationCounted_cost f)
      (Affine.preprocessingEliminationLimit_mono hm))


/-- Quotient key construction has a polynomial bit charge at a fixed
    logarithmic rank-cap factor, from the original DIMACS byte count. -/
theorem solveDimacs_quotient_packing (factor : Nat) (input : String) (b : Bool) (nodes : Nat)
    (h : solveDimacs factor input = .ok (.verdict b nodes)) :
    ∃ f, Dimacs.parseDimacs input = .ok f ∧
      ((Affine.preprocess f = .ok .contradictory ∧ nodes = 1) ∨
        ∃ n rows plan, Affine.preprocess f = .ok (.residual n rows) ∧
          Affine.runPlan n rows (Accounting.budget rows) plan = .ok (.verdict b nodes) ∧
          plan.quotientPackingCost ≤ (1 + 8 * input.utf8ByteSize^2) *
            (2 * ((8 * input.utf8ByteSize + 1)^(factor * 2) *
              Affine.packingJoinLimit (factor * (8 * input.utf8ByteSize + 1))))) := by
  cases hp : Dimacs.parseDimacs input with
  | error msg => simp [solveDimacs, hp, Except.bind] at h
  | ok f =>
    have hs : Affine.solve f (rankCap factor input) = .ok (.verdict b nodes) := by
      simpa [solveDimacs, hp, Except.bind] using h
    refine ⟨f, rfl, ?_⟩
    rcases Affine.solve_plan_resources _ _ _ _ hs with ⟨he, _, hn⟩ | ⟨n, rows, p, he, _, hr, hc, hpaid, hroot⟩
    · exact Or.inl ⟨he, hn⟩
    · exact Or.inr ⟨n, rows, p, he, hr, p.log_rank_quotientPackingCost
        (8 * input.utf8ByteSize) factor _ hc hpaid
        (Nat.le_trans hroot (preprocessBudget input f n rows hp he))⟩


private def residualBudgetLimit (bytes : Nat) : Nat := 1 + 8 * bytes^2

private def planTerminalCharge (n cap : Nat) (p : Affine.Plan) : Nat :=
  p.binarySearchCost n + p.quotientPackingCost + (cap + 1) * p.quotientComparisons +
    p.quotientPreparationCost n

private def coveredTerminalLimit (factor bytes : Nat) : Nat :=
  let budget := residualBudgetLimit bytes
  let size := 8 * bytes + 1
  budget * Affine.binaryPlanUnitLimit (3 * bytes) budget +
    budget * (2 * (size^(factor * 2) * Affine.packingJoinLimit (factor * size))) +
    ((factor + 1) * size) * (budget * (16 * size^(factor * 3))) +
    budget * (2 * Affine.quotientPreparationNodeLimit (3 * bytes) (budget + factor * size))

private theorem planTerminalCharge_le (factor : Nat) (input : String) (n : Nat) (p : Affine.Plan)
    (hn : n ≤ 3 * input.utf8ByteSize) (hq : p.quotientBounded (rankCap factor input))
    (hp : p.accounting.paid = true) (hb : p.accounting.credit ≤ residualBudgetLimit input.utf8ByteSize) :
    planTerminalCharge n (rankCap factor input) p ≤ coveredTerminalLimit factor input.utf8ByteSize := by
  have hs := Nat.le_trans (p.binarySearchCost_le _ _ _ hn hp hb) (Nat.mul_le_mul_right _ hb)
  have hpack := p.log_rank_quotientPackingCost (8 * input.utf8ByteSize) factor _ hq hp hb
  have hcmp := p.log_rank_quotientComparisons (8 * input.utf8ByteSize) factor _ hq hp hb
  have hcap : rankCap factor input + 1 ≤ (factor + 1) * (8 * input.utf8ByteSize + 1) := by
    have hlog := Nat.mul_le_mul_left factor (Nat.log2_le_self (8 * input.utf8ByteSize + 1))
    rw [rankCap, Nat.add_mul, Nat.one_mul]
    omega
  let budget := residualBudgetLimit input.utf8ByteSize
  let size := budget + factor * (8 * input.utf8ByteSize + 1)
  have hc : rankCap factor input ≤ size := by
    change rankCap factor input ≤ budget + factor * (8 * input.utf8ByteSize + 1)
    unfold rankCap
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)) (Nat.le_add_left _ _)
  have hbudget : p.accounting.credit ≤ size := Nat.le_trans hb (Nat.le_add_right _ _)
  have hv := Nat.le_trans (p.quotientPreparationCost_le _ _ _ _ hn hc hq hp hbudget)
    (Nat.mul_le_mul_right _ hb)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs hpack) (Nat.mul_le_mul hcap hcmp)) hv

/-- Execute the original solver and retain the charges covered by the
component cost theorems. Planner visits and parity scan probes contribute one unit each.
Terminal charges sum over the entire paid plan, an upper bound when
evaluation exits early. Other work inside planner visits, preprocessing,
validation, and terminal setup is outside this account. The algebraic
span and intersection checks of quotient validation and the coordinate
setup of quotient leaves and joins are charged, as are the intersections
for attempted quotient planner cuts. -/
def solveDimacsCoveredCounted (factor : Nat) (input : String) : Except String Affine.Outcome × Nat :=
  let parsed := Dimacs.parseDimacsDecimalCounted input
  let parsing := (Dimacs.linesCounted input).2 + parsed.2
  match parsed.1 with
  | .error msg => (.error msg, parsing)
  | .ok f =>
    let affine := Affine.preprocessEliminationCounted f
    let initialCharge := parsing + affine.2 + Affine.preprocessingParityVisits f
    match affine.1 with
    | .error msg => (.error msg, initialCharge)
    | .ok .contradictory => (.ok (.verdict false 1), initialCharge)
    | .ok (.residual n rows) =>
      let cap := rankCap factor input
      let planned := Affine.planResidualCounted n cap rows
      let cost := initialCharge + planned.2 + Affine.plannerIntersectionWork n cap rows
      match planned.1 with
      | .error msg => (.error msg, cost)
      | .ok none => (.ok .outside, cost)
      | .ok (some p) =>
        let budget := Accounting.budget rows
        let terminals := if p.accounting.paid && decide (p.accounting.credit ≤ budget) then
          planTerminalCharge n cap p else 0
        (Affine.runPlan n rows budget p, cost + terminals)

theorem solveDimacsCoveredCounted_result (factor : Nat) (input : String) :
    (solveDimacsCoveredCounted factor input).1 = solveDimacs factor input := by
  simp only [solveDimacsCoveredCounted, Dimacs.parseDimacsDecimalCounted_result,
    Affine.preprocessEliminationCounted_result, solveDimacs, Affine.solve, Except.bind]
  cases hp : Dimacs.parseDimacs input with
  | error => rfl
  | ok f =>
    dsimp only
    cases he : Affine.preprocess f with
    | error => rfl
    | ok pre =>
      cases pre with
      | contradictory => rfl
      | residual n rows =>
        dsimp only
        rw [Affine.solvePreprocessed_residual]
        cases (Affine.planResidualCounted n (rankCap factor input) rows).1 with
        | error => rfl
        | ok p => cases p <;> rfl

/-- Polynomial allowance in the original byte size for the covered work,
with the rank-cap factor held fixed. -/
def coveredSolverLimit (factor bytes : Nat) : Nat :=
  (23 * bytes + 9) + 352 * (bytes + 1)^3 + Affine.preprocessingEliminationLimit bytes +
    18 * bytes^2 + 2 * residualBudgetLimit bytes +
    2 * residualBudgetLimit bytes * Affine.quotientPlanningUnitLimit (3 * bytes) (residualBudgetLimit bytes) +
    coveredTerminalLimit factor bytes

theorem solveDimacsCoveredCounted_cost (factor : Nat) (input : String) :
    (solveDimacsCoveredCounted factor input).2 ≤ coveredSolverLimit factor input.utf8ByteSize := by
  have hl := Dimacs.linesCounted_cost input
  have hd := Dimacs.parseDimacsDecimalCounted_cost input
  unfold coveredSolverLimit
  simp only [solveDimacsCoveredCounted, Dimacs.parseDimacsDecimalCounted_result,
    Affine.preprocessEliminationCounted_result]
  cases hparse : Dimacs.parseDimacs input with
  | error => dsimp only; omega
  | ok f =>
    dsimp only
    have hm := Nat.le_trans (Dimacs.length_le_tokenMass f) (Dimacs.tokenMass_le_bytes input f hparse)
    have he := Nat.le_trans (Affine.preprocessEliminationCounted_cost f)
      (Affine.preprocessingEliminationLimit_mono hm)
    have hparity := Nat.le_trans (Affine.preprocessingParityVisits_le f)
      (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left hm 2))
    cases hpre : Affine.preprocess f with
    | error => dsimp only; omega
    | ok pre =>
      cases pre with
      | contradictory => dsimp only; omega
      | residual n rows =>
        dsimp only
        have hb : Accounting.budget rows ≤ residualBudgetLimit input.utf8ByteSize :=
          preprocessBudget input f n rows hparse hpre
        have hplanWork := Affine.plannerIntersectionWork_le n (3 * input.utf8ByteSize)
          (rankCap factor input) rows _ (solveDimacs_residual_dimension input f n rows hparse hpre) hb
        have hv := Nat.le_trans (Affine.planResidualCounted_visits n (rankCap factor input) rows)
          (Nat.mul_le_mul_left 2 hb)
        cases hplan : (Affine.planResidualCounted n (rankCap factor input) rows).1 with
        | error => dsimp only; omega
        | ok opt =>
          cases opt with
          | none => dsimp only; omega
          | some p =>
            dsimp only
            by_cases hpaid : (p.accounting.paid &&
                decide (p.accounting.credit ≤ Accounting.budget rows)) = true
            · have hpay := Bool.and_eq_true_iff.mp hpaid
              have hcredit : p.accounting.credit ≤ Accounting.budget rows := of_decide_eq_true hpay.2
              have ht := planTerminalCharge_le factor input n p
                (solveDimacs_residual_dimension input f n rows hparse hpre)
                (Affine.planResidualCounted_quotientBounded _ _ _ _ hplan)
                hpay.1 (Nat.le_trans hcredit hb)
              rw [if_pos hpaid]
              omega
            · rw [if_neg hpaid]
              omega


private def HasPolynomialBound (f : Nat → Nat) : Prop :=
  ∃ coefficient degree : Nat, ∀ n, f n ≤ coefficient * (n + 1)^degree

private theorem polynomialConstant (c : Nat) : HasPolynomialBound (fun _ => c) :=
  ⟨c, 0, by simp⟩

private theorem polynomialInput : HasPolynomialBound (fun n => n) :=
  ⟨1, 1, by simp⟩

private theorem polynomialAdd {f g : Nat → Nat}
    (hf : HasPolynomialBound f) (hg : HasPolynomialBound g) :
    HasPolynomialBound (fun n => f n + g n) := by
  obtain ⟨a, i, hi⟩ := hf
  obtain ⟨b, j, hj⟩ := hg
  refine ⟨a + b, max i j, fun n => ?_⟩
  have hp : 0 < n + 1 := Nat.succ_pos _
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans (hi n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.le_max_left _ _))))
    (Nat.le_trans (hj n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.le_max_right _ _))))

private theorem polynomialMul {f g : Nat → Nat}
    (hf : HasPolynomialBound f) (hg : HasPolynomialBound g) :
    HasPolynomialBound (fun n => f n * g n) := by
  obtain ⟨a, i, hi⟩ := hf
  obtain ⟨b, j, hj⟩ := hg
  refine ⟨a * b, i + j, fun n => ?_⟩
  rw [Nat.pow_add]
  calc
    _ ≤ (a * (n + 1)^i) * (b * (n + 1)^j) := Nat.mul_le_mul (hi n) (hj n)
    _ = _ := by ac_rfl

private theorem polynomialPow {f : Nat → Nat} (hf : HasPolynomialBound f) (k : Nat) :
    HasPolynomialBound (fun n => f n ^ k) := by
  obtain ⟨a, i, hi⟩ := hf
  refine ⟨a^k, i * k, fun n => ?_⟩
  rw [Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (hi n) k


set_option maxHeartbeats 500000 in
/-- For each fixed rank-cap factor, a single polynomial bounds the
combined charges on all inputs, including errors and outside outcomes. -/
theorem solveDimacsCoveredCounted_polynomial (factor : Nat) :
    ∃ coefficient degree : Nat, ∀ input,
      (solveDimacsCoveredCounted factor input).2 ≤ coefficient * (input.utf8ByteSize + 1)^degree := by
  have hprefix : HasPolynomialBound (fun bytes =>
      (23 * bytes + 9) + 352 * (bytes + 1)^3 + Affine.preprocessingEliminationLimit bytes +
        18 * bytes^2 + 2 * residualBudgetLimit bytes) := by
    unfold Affine.preprocessingEliminationLimit residualBudgetLimit
    repeat first
    | exact polynomialInput
    | exact polynomialConstant _
    | apply polynomialAdd
    | apply polynomialMul
    | apply polynomialPow
  have hplan : HasPolynomialBound (fun bytes =>
      2 * residualBudgetLimit bytes * Affine.quotientPlanningUnitLimit (3 * bytes)
        (residualBudgetLimit bytes)) := by
    unfold Affine.quotientPlanningUnitLimit Affine.intersectionLimit Affine.eliminationCharge
      residualBudgetLimit
    repeat first
    | exact polynomialInput
    | exact polynomialConstant _
    | apply polynomialAdd
    | apply polynomialMul
    | apply polynomialPow
  have hterminal : HasPolynomialBound (coveredTerminalLimit factor) := by
    unfold coveredTerminalLimit
    dsimp only
    apply polynomialAdd
    · unfold Affine.binaryPlanUnitLimit Affine.binarySearchLimit Affine.packingJoinLimit
        Affine.packingStepLimit residualBudgetLimit
      repeat first
      | exact polynomialInput
      | exact polynomialConstant _
      | apply polynomialAdd
      | apply polynomialMul
      | apply polynomialPow
    · apply polynomialMul
      · unfold residualBudgetLimit
        exact polynomialAdd (polynomialConstant 1)
          (polynomialMul (polynomialConstant 8) (polynomialPow polynomialInput 2))
      · apply polynomialMul (polynomialConstant 2)
        unfold Affine.quotientPreparationNodeLimit
        apply polynomialAdd
        · unfold Affine.quotientValidationNodeLimit Affine.inclusionLimit Affine.eliminationCharge
            residualBudgetLimit
          repeat first
          | exact polynomialInput
          | exact polynomialConstant _
          | apply polynomialAdd
          | apply polynomialMul
          | apply polynomialPow
        · unfold Affine.quotientSetupNodeLimit Affine.intersectionLimit Affine.quotientCoordinatesLimit
            Affine.eliminationCharge residualBudgetLimit
          repeat first
          | exact polynomialInput
          | exact polynomialConstant _
          | apply polynomialAdd
          | apply polynomialMul
          | apply polynomialPow
  have h : HasPolynomialBound (coveredSolverLimit factor) :=
    polynomialAdd (polynomialAdd hprefix hplan) hterminal
  obtain ⟨a, k, h⟩ := h
  exact ⟨a, k, fun input => Nat.le_trans (solveDimacsCoveredCounted_cost factor input)
    (h input.utf8ByteSize)⟩

end GuardedPooling

