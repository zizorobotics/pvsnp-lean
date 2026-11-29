import GuardedPooling.Solver

/-! Source-level bit charges for affine elimination, quotient evaluation, and the plan ledger.
The executable-refinement lemmas identify the operations covered by each charge.
A single cost semantics for all solver phases remains to be proved. -/
namespace GuardedPooling.Affine

/-!
For the executable solver, write L for DIMACS input bits and
Q = 2^(factor * floor(log2(L + 1))). Use a bit-cost RAM with a
conservative quadratic charge for arithmetic on words of at most O(L)
bits. For fixed factor a conservative source-level bound is
O((L + 1)^12 * Q^3). The accounting below separates the phases.

* Decimal tokenization and parsing scan O(L) bytes. There are at most L
  numeric tokens, and even charging each decimal digit a quadratic
  operation on an O(L)-bit integer costs O((L + 1)^3) in total.
  Header values are compared, not used for allocating variable arrays.
  Variable indices are labels;
  dense mask width is the number of distinct occurring variables, at most
  three times the number of retained clauses.
* Complement sweeps run at most as many iterations as input clauses. One
  sweep sorts and scans at most that many rows. It tests at most three
  twins per row by deterministic list search. The recursive sweep count
  is bounded by the original row count and each accepted step keeps
  at most as many clauses. Parity extraction tests at
  most eight sign patterns per support. All parity masks fit in the
  dense dimension. Echelon reductions scan the current basis once;
  insertion makes one pass to place a fresh pivot. A bound of O((L + 1)^8) covers this
  phase with quadratic bit costs, including list traversal and allocation.
* The planner's checked clause-occurrence budgets pay for both children.
  An admitted or rejected traversal has at most O(L + 1) attempted plan
  nodes by the same accounting, since every attempted child is charged
  before recursion. A node performs component and guard tests and may
  build one rank-tested balanced hierarchy with at most twice as many
  nodes as clauses. Each cut scans the leaf formula and performs
  polynomial work in its forms. The pre-evaluation validator reconstructs
  child scopes and checks equality of the two spans with eliminations.
  Its word sizes and input lists are bounded by the formula dimension
  and number of clause occurrences. At a binary leaf the original graph
  test runs once, followed by at most one graph test per occurring form
  to select the assignment. Unit clauses add no new form and at most one
  extra edge each. In a leaf with V occurring forms and M clauses, there
  are at most V + 1 graph tests on O(M + V) clauses and at most 2V
  searches per test. Each search has at most 2V rounds. One round scans
  the edge list and uses list membership and deduplication on at most
  O(M + V) entries. This gives O((M + V + 1)^5) comparisons per binary
  leaf, including the assignment check. The affine consistency check
  for the collected units is polynomial elimination on O(L)-bit masks.
  The O((L + 1)^10) envelope covers this work and the planner and
  validation operations above.
* Quotient evaluation at one join scans at most Q^2 pairs. It computes
  coordinate maps by row reduction on input-bounded masks. The dense
  row-table pass compares at most Q outputs against at most Q^2
  candidates. The extra factor Q for this pass is included in the bound.
  Across the plan and its quotient hierarchies the number of such joins
  is at most O((L + 1)^2). Keys are packed from at most O(L + 1)
  coordinates, each evaluated by a bit scan. All table row labels fit in
  the corresponding cut rank. This gives the stated exponent with room
  for bit addresses and list bookkeeping. For fixed factor, Q ≤ (L + 1)^factor.

This source-level argument is a whole-program estimate. The metered
components account for particular operations. Canonicalization, parity
extraction, full planner and certificate validation work, and the complete
cost of each terminal still need to be composed in a whole-program theorem.
-/

/-- A comparison reads one pair of fixed-width bit positions per step.
    The recursive short circuit matches equality for words within the width. -/
def wordEqualBits (a b : Word) : Nat → Bool × Nat
  | 0 => (true, 0)
  | width + 1 =>
    if a.testBit width == b.testBit width then
      let (equal, visits) := wordEqualBits a b width
      (equal, visits + 1)
    else (false, 1)

private theorem wordEqualBits_spec (a b : Word) (width : Nat) :
    ((wordEqualBits a b width).1 = true ↔
      ∀ i < width, a.testBit i = b.testBit i) ∧ (wordEqualBits a b width).2 ≤ width := by
  induction width with
  | zero => simp [wordEqualBits]
  | succ width ih =>
    by_cases h : a.testBit width = b.testBit width
    · simp only [wordEqualBits, beq_iff_eq, h, if_true]
      constructor
      · rw [ih.1]
        constructor
        · intro hp i hi
          by_cases he : i = width
          · simpa [he] using h
          · exact hp i (by omega)
        · exact fun hp i hi => hp i (by omega)
      · exact Nat.succ_le_succ ih.2
    · simp only [wordEqualBits, beq_iff_eq, h, if_false]
      exact ⟨⟨by simp, fun hw => (h (hw width (by omega))).elim⟩, by omega⟩

theorem wordEqualBits_exact (a b : Word) (width : Nat)
    (ha : a < 2 ^ width) (hb : b < 2 ^ width) : (wordEqualBits a b width).1 = (a == b) := by
  have he : (wordEqualBits a b width).1 = true ↔ a = b := by
    rw [(wordEqualBits_spec a b width).1]
    exact ⟨row_bits_unique a b width ha hb, fun eq i _ => by simp [eq]⟩
  cases h : (wordEqualBits a b width).1 <;> simp_all

def containsBits (width : Nat) (w : Word) : List Word → Bool × Nat
  | [] => (false, 0)
  | x :: xs =>
    let (equal, work) := wordEqualBits w x width
    if equal then (true, work + 1)
    else
      let (found, rest) := containsBits width w xs
      (found, work + 1 + rest)

theorem containsBits_exact (width : Nat) (w : Word) (xs : List Word)
    (hw : w < 2 ^ width) (hx : ∀ x ∈ xs, x < 2 ^ width) :
    (containsBits width w xs).1 = xs.contains w ∧
      (containsBits width w xs).2 ≤ (width + 1) * containsComparisons w xs := by
  induction xs with
  | nil => simp [containsBits, containsComparisons]
  | cons x xs ih =>
    have hrec := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
    have he := wordEqualBits_exact w x width hw (hx x (by simp))
    have hb := (wordEqualBits_spec w x width).2
    cases hword : wordEqualBits w x width with
    | mk equal work =>
      cases hex : containsBits width w xs with
      | mk found rest =>
        simp only [hword, hex] at he hb hrec
        cases h : (x == w)
        · have hn : x ≠ w := by simpa using h
          have hrev : (w == x) = false := beq_eq_false_iff_ne.mpr hn.symm
          have hf : equal = false := he.trans hrev
          simp only [containsBits, containsComparisons, hword, hex, hf, h,
            Bool.false_eq_true, if_false, List.contains_cons, hrev, Bool.false_or, Nat.mul_add, Nat.mul_one]
          exact ⟨hrec.1, by have := hrec.2; omega⟩
        · have hn : x = w := by simpa using h
          have hrev : (w == x) = true := beq_iff_eq.mpr hn.symm
          have ht : equal = true := he.trans hrev
          simp only [containsBits, containsComparisons, hword, ht, h, if_true, List.contains_cons,
            hrev, Bool.true_or, Nat.mul_one]
          exact ⟨True.intro, Nat.succ_le_succ hb⟩

/-- The dense row scan returns the same table with an explicit bit charge
    for its fixed-width word comparisons. -/
def rowTableMetered (width : Nat) (candidates : List Word) : List Word × Nat :=
  (rowTable width candidates, (width + 1) * tableComparisons width candidates)

theorem join_table_comparisons (width : Nat) (left right : List Word)
    (lhs rhs : Word → Word) (output : Word × Word → Word) :
    tableComparisons width ((compatiblePairs left right lhs rhs).map output) ≤
      2 ^ width * (left.length * right.length) := by
  apply Nat.le_trans (tableComparisons_le _ _)
  apply Nat.mul_le_mul_left
  simp only [List.length_map]
  exact compatiblePairs_bound _ _ _ _

theorem rowTableMetered_cost (width : Nat) (candidates : List Word) :
    (rowTableMetered width candidates).2 ≤ (width + 1) * (2 ^ width * candidates.length) :=
  Nat.mul_le_mul_left _ (tableComparisons_le _ _)

theorem QuotientTree.cut_le (tree : QuotientTree) (cap : Nat) (h : tree.within cap) :
    tree.cut.length ≤ cap := by
  cases tree with
  | leaf => exact h
  | join => exact h.1

theorem QuotientTree.scans_le (tree : QuotientTree) (cap : Nat) (h : tree.within cap) :
    tree.scanLimit ≤ tree.nodes * (8 * (2 ^ cap) ^ 3) := by
  induction tree with
  | leaf c cut =>
    have hw : 2 ^ cut.length ≤ 2 ^ cap := Nat.pow_le_pow_right (by decide) h
    have hq : 1 ≤ 2 ^ cap := Nat.one_le_pow _ _ (by decide)
    simp only [scanLimit, nodes, Nat.one_mul]
    have hsq : 2 ^ cap ≤ 2 ^ cap * 2 ^ cap := by
      simpa using Nat.mul_le_mul_left (2 ^ cap) hq
    have hcube : 2 ^ cap * 2 ^ cap ≤ (2 ^ cap) ^ 3 := by
      simpa [Nat.pow_succ, Nat.mul_assoc] using
        Nat.mul_le_mul_left (2 ^ cap * 2 ^ cap) hq
    exact Nat.mul_le_mul_left _ (Nat.le_trans hw (Nat.le_trans hsq hcube))
  | join a b cut ia ib =>
    let q := 2 ^ cap
    have ha : a.scanLimit ≤ a.nodes * (8 * q ^ 3) := ia h.2.1
    have hb : b.scanLimit ≤ b.nodes * (8 * q ^ 3) := ib h.2.2
    have hq : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
    have hp : 2 ^ a.cut.length * 2 ^ b.cut.length ≤ q * q :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (a.cut_le cap h.2.1))
        (Nat.pow_le_pow_right (by decide) (b.cut_le cap h.2.2))
    have hc : 2 ^ cut.length ≤ q := Nat.pow_le_pow_right (by decide) h.1
    have hprod := Nat.mul_le_mul hc hp
    have hterm : q * q + q * (q * q) ≤ 8 * q ^ 3 := by
      have hpow : q * q ≤ q ^ 3 := by
        simpa [Nat.pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left (q * q) hq
      have hh : q * (q * q) = q ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      omega
    simp only [scanLimit, nodes, Nat.add_mul, Nat.one_mul]
    dsimp [q] at *
    omega

theorem capped_width (inputBits factor : Nat) :
    2 ^ (factor * (inputBits + 1).log2) ≤ (inputBits + 1) ^ factor := by
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

theorem QuotientTree.log_rank_scan_bound (tree : QuotientTree) (inputBits factor : Nat)
    (h : tree.within (factor * (inputBits + 1).log2)) :
    tree.scanLimit ≤ tree.nodes * (8 * (inputBits + 1) ^ (factor * 3)) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (tree.scans_le _ h) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (capped_width inputBits factor) 3)))

theorem planned_log_rank_scan_bound (f : Formula) (tree : QuotientTree) (inputBits factor : Nat)
    (h : planQuotient f (factor * (inputBits + 1).log2) = some tree) :
    tree.scanLimit ≤ tree.nodes * (8 * (inputBits + 1) ^ (factor * 3)) :=
  tree.log_rank_scan_bound inputBits factor (planQuotient_within _ _ _ h)

/-- With fixed-width row keys, charge one comparison up to one bit per
    key position plus one end-of-word check. This covers the bounded
    comparisons, independently of row multiplicity. -/
theorem planned_log_rank_comparison_bits (f : Formula) (tree : QuotientTree)
    (inputBits factor : Nat) (h : planQuotient f (factor * (inputBits + 1).log2) = some tree) :
    (factor * (inputBits + 1).log2 + 1) * tree.scanLimit ≤
      (factor + 1) * (inputBits + 1) * (tree.nodes * (8 * (inputBits + 1) ^ (factor * 3))) := by
  have hl : (inputBits + 1).log2 ≤ inputBits + 1 := Nat.log2_le_self _
  have hm := Nat.mul_le_mul_left factor hl
  have hk : factor * (inputBits + 1).log2 + 1 ≤ (factor + 1) * (inputBits + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.mul_le_mul hk (planned_log_rank_scan_bound _ _ _ _ h)

/-- Upper bound for the comparisons counted at all quotient terminals,
    including terminals the evaluator may skip after an earlier error. -/
def Plan.quotientComparisons : Plan → Nat
  | .constant _ | .binary _ => 0
  | .quotient _ _ t => (evaluateQuotientCounted t).2
  | .product a b .. | .guard a b .. => a.quotientComparisons + b.quotientComparisons

theorem Plan.quotientComparisons_le (p : Plan) (cap : Nat)
    (hcap : p.quotientBounded cap) (hpaid : p.accounting.paid = true) :
    p.quotientComparisons ≤ p.accounting.credit * (16 * (2 ^ cap) ^ 3) := by
  induction p with
  | constant => simp [quotientComparisons]
  | binary => simp [quotientComparisons]
  | quotient n f t =>
    obtain ⟨ht, hf⟩ := hcap
    have hn : t.nodes ≤ 2 * Accounting.budget f := by
      have he := t.nodes_eq
      rw [hf] at he
      have len (f : Formula) : f.length ≤ Accounting.mass f := by
        induction f with
        | nil => simp [Accounting.mass]
        | cons r rest ih => simp only [Accounting.mass, List.length_cons]; omega
      have hm := len f
      unfold Accounting.budget
      omega
    calc
      (Plan.quotient n f t).quotientComparisons ≤ t.scanLimit := evaluateQuotientCounted_le t
      _ ≤ t.nodes * (8 * (2 ^ cap) ^ 3) := t.scans_le cap ht
      _ ≤ (2 * Accounting.budget f) * (8 * (2 ^ cap) ^ 3) := Nat.mul_le_mul_right _ hn
      _ = (Plan.quotient n f t).accounting.credit * (16 * (2 ^ cap) ^ 3) := by
        change (2 * Accounting.budget f) * (8 * (2 ^ cap) ^ 3) =
          Accounting.budget f * (16 * (2 ^ cap) ^ 3)
        have hmul : (2 : Nat) * 8 = 16 := rfl
        rw [← hmul]
        ac_rfl
  | product a b credit fa fb ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hpaid
    have hsum := Nat.add_le_add (ia hcap.1 hpaid.1.1) (ib hcap.2 hpaid.1.2)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hpaid.2)
  | guard a b credit word ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hpaid
    have hsum := Nat.add_le_add (ia hcap.1 hpaid.1.1) (ib hcap.2 hpaid.1.2)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hpaid.2)

theorem Plan.log_rank_quotientComparisons (p : Plan) (inputBits factor rootBudget : Nat)
    (hcap : p.quotientBounded (factor * (inputBits + 1).log2)) (hpaid : p.accounting.paid = true)
    (hroot : p.accounting.credit ≤ rootBudget) :
    p.quotientComparisons ≤ rootBudget * (16 * (inputBits + 1) ^ (factor * 3)) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (p.quotientComparisons_le _ hcap hpaid)
    (Nat.mul_le_mul hroot (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (capped_width inputBits factor) 3)))

/-- Word size is retained across each actual pivot reduction. Tags and
vectors can use different widths, including one-bit affine row tags. -/
theorem reduce_retains_width (basis : Basis) (r : Row) (vBits tBits : Nat)
    (hinput : r.vector < 2 ^ vBits ∧ r.tag < 2 ^ tBits)
    (hb : ∀ p ∈ basis, p.2.vector < 2 ^ vBits ∧ p.2.tag < 2 ^ tBits) :
    (reduce basis r).vector < 2 ^ vBits ∧ (reduce basis r).tag < 2 ^ tBits := by
  induction basis generalizing r with
  | nil => exact hinput
  | cons p basis ih =>
    obtain ⟨i, row⟩ := p
    have hp := hb (i, row) (by simp)
    have ht : ∀ p ∈ basis, p.2.vector < 2 ^ vBits ∧ p.2.tag < 2 ^ tBits :=
      fun p hm => hb p (List.mem_cons_of_mem _ hm)
    change (reduce basis (if r.vector.testBit i then _ else r)).vector < 2 ^ vBits ∧
      (reduce basis (if r.vector.testBit i then _ else r)).tag < 2 ^ tBits
    split <;> apply ih _ _ ht
    · exact ⟨Nat.xor_lt_two_pow hinput.1 hp.1, Nat.xor_lt_two_pow hinput.2 hp.2⟩
    · exact hinput

/-- Charge one bit inspection and a full bitwise XOR of each bounded word.
    This is a fixed-width bit-vector model for the pivot scan. -/
def reduceMetered (vBits tBits : Nat) (basis : Basis) (input : Row) : Row × Nat :=
  match basis with
  | [] => (input, 0)
  | p :: rest =>
    let (result, cost) := reduceMetered vBits tBits rest (reduceStep input p)
    (result, cost + 1 + if input.vector.testBit p.1 then vBits + tBits else 0)

theorem reduceMetered_result (vBits tBits : Nat) (basis : Basis) (input : Row) :
    (reduceMetered vBits tBits basis input).1 = reduce basis input := by
  induction basis generalizing input with
  | nil => rfl
  | cons p rest ih => exact ih (reduceStep input p)

theorem reduceMetered_cost (vBits tBits : Nat) (basis : Basis) (input : Row) :
    (reduceMetered vBits tBits basis input).2 ≤ basis.length * (1 + vBits + tBits) := by
  induction basis generalizing input with
  | nil => simp [reduceMetered]
  | cons p rest ih =>
    have h := ih (reduceStep input p)
    simp only [reduceMetered, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega



/-- Charge a word operation using quadratic bit-cost RAM arithmetic.
    The two widths cover the vector and tag, and their bit positions. -/
private def eliminationCharge (vectorBits tagBits : Nat) : Nat :=
  (vectorBits + tagBits + 2)^2

private def placePivotVisits (pivot : Nat) : Basis → Nat
  | [] => 1
  | p :: rest => if p.1 < pivot then 1 else 1 + placePivotVisits pivot rest

private theorem placePivotVisits_le (pivot : Nat) (basis : Basis) :
    placePivotVisits pivot basis ≤ basis.length + 1 := by
  induction basis with
  | nil => simp [placePivotVisits]
  | cons p rest ih =>
    simp only [placePivotVisits, List.length_cons]
    split <;> omega

/-- Meter reduction, the zero test, pivot discovery and pivot insertion.
    The charge covers a full scan of each participating vector or tag
    for a word operation. -/
def insertCounted (vectorBits tagBits : Nat) (basis : Basis) (input : Row) :
    (Basis × Row) × Nat :=
  let reduced := (reduceMetered vectorBits tagBits basis input).1
  let work := eliminationCharge vectorBits tagBits * (basis.length + 1)
  if reduced.vector == 0 then ((basis, reduced), work)
  else
    let pivot := reduced.vector.log2
    ((placePivot (pivot, reduced) basis, reduced),
      work + eliminationCharge vectorBits tagBits * (1 + placePivotVisits pivot basis))

theorem insertCounted_result (v t : Nat) (basis : Basis) (r : Row) :
    (insertCounted v t basis r).1 = insert basis r := by
  simp [insertCounted, reduceMetered_result, insert]
  split <;> rfl

theorem insertCounted_cost (v t : Nat) (basis : Basis) (r : Row) :
    (insertCounted v t basis r).2 ≤ (v + t + 2)^2 * (2 * basis.length + 3) := by
  simp only [insertCounted, eliminationCharge]
  split
  · apply Nat.mul_le_mul_left
    omega
  · rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have h := placePivotVisits_le (reduceMetered v t basis r).1.vector.log2 basis
    omega

private theorem placePivot_length (p : Nat × Row) (basis : Basis) :
    (placePivot p basis).length = basis.length + 1 := by
  induction basis with
  | nil => rfl
  | cons q rest ih =>
    by_cases h : q.1 < p.1 <;> simp [placePivot, h, ih]

private theorem insert_length (basis : Basis) (r : Row) :
    (insert basis r).1.length ≤ basis.length + 1 := by
  dsimp only [insert]
  split
  · simp
  · simp [placePivot_length]

/-- Gaussian elimination with the same early exit on a contradictory row
    as the executable equation solver. -/
def equationBasisCounted (width : Nat) (basis : Basis) : List Equation → Option Basis × Nat
  | [] => (some basis, 0)
  | eq :: rest =>
    let inserted := insertCounted width 1 basis eq.asRow
    let (next, r) := inserted.1
    let here := inserted.2 + eliminationCharge width 1
    if r.vector == 0 && r.tag.testBit 0 then (none, here)
    else
      let tail := equationBasisCounted width next rest
      (tail.1, here + tail.2)

theorem equationBasisCounted_result (width : Nat) (basis : Basis) (eqs : List Equation) :
    (equationBasisCounted width basis eqs).1 = equationBasis basis eqs := by
  induction eqs generalizing basis with
  | nil => rfl
  | cons eq rest ih =>
    simp only [equationBasisCounted, insertCounted_result, equationBasis]
    split
    · rfl
    · exact ih _

theorem equationBasisCounted_cost (width : Nat) (basis : Basis) (eqs : List Equation) :
    (equationBasisCounted width basis eqs).2 ≤
      eqs.length * ((width + 1 + 2)^2 * (2 * (basis.length + eqs.length) + 4)) := by
  induction eqs generalizing basis with
  | nil => simp [equationBasisCounted]
  | cons e es ih =>
    let next := (insertCounted width 1 basis e.asRow).1.1
    have hnext : next.length ≤ basis.length + 1 := by
      simpa only [next, insertCounted_result] using insert_length basis e.asRow
    let unit := eliminationCharge width 1
    let step := unit * (2 * (basis.length + (e :: es).length) + 4)
    have hstep : (insertCounted width 1 basis e.asRow).2 + unit ≤ step := by
      have hc := insertCounted_cost width 1 basis e.asRow
      change (insertCounted width 1 basis e.asRow).2 ≤ unit * (2 * basis.length + 3) at hc
      apply Nat.le_trans (Nat.add_le_add_right hc unit)
      change unit * (2 * basis.length + 3) + unit ≤ step
      calc
        _ = unit * (2 * basis.length + 3 + 1) := by simp only [Nat.mul_add, Nat.mul_one]
        _ ≤ step := by apply Nat.mul_le_mul_left; simp only [List.length_cons]; omega
    have htail : (equationBasisCounted width next es).2 ≤ es.length * step := by
      apply Nat.le_trans (ih next)
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      simp only [List.length_cons]
      omega
    change (equationBasisCounted width basis (e :: es)).2 ≤ (e :: es).length * step
    simp only [equationBasisCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · exact Nat.le_trans hstep (Nat.le_add_left _ _)
    · change (insertCounted width 1 basis e.asRow).2 + unit +
        (equationBasisCounted width next es).2 ≤ es.length * step + step
      omega

/-- Arithmetic work of Gaussian preprocessing up to the coordinate-form
    array produced by parameterization, including the inconsistent branch. -/
def parameterizeCounted (dimension : Nat) (eqs : List Equation) : Option (Array Form) × Nat :=
  let built := equationBasisCounted dimension [] eqs
  match built.1 with
  | none => (none, built.2 + 1)
  | some basis =>
    let forms := ((List.range dimension).map (coordinateForm basis)).toArray
    (some forms, built.2 + 1 + dimension *
      ((basis.length + 3) * eliminationCharge dimension 1))

theorem parameterizeCounted_result (n : Nat) (eqs : List Equation) :
    (parameterizeCounted n eqs).1 = parameterize n eqs := by
  simp only [parameterizeCounted, equationBasisCounted_result, parameterize]
  cases equationBasis [] eqs <;> rfl

private theorem equationBasis_length (basis : Basis) (eqs : List Equation) (result : Basis)
    (h : equationBasis basis eqs = some result) :
    result.length ≤ basis.length + eqs.length := by
  induction eqs generalizing basis with
  | nil =>
    have he : basis = result := Option.some.inj h
    simp [he]
  | cons e es ih =>
    cases he : insert basis e.asRow with
    | mk next r =>
      have hl : next.length ≤ basis.length + 1 := by simpa [he] using insert_length basis e.asRow
      simp only [equationBasis, he] at h
      split at h
      · cases h
      · have := ih next h
        simp only [List.length_cons]
        omega

theorem parameterizeCounted_cost (n : Nat) (eqs : List Equation) :
    (parameterizeCounted n eqs).2 ≤
      eqs.length * ((n + 1 + 2)^2 * (2 * eqs.length + 4)) + 1 +
        n * ((eqs.length + 3) * (n + 1 + 2)^2) := by
  have hb := equationBasisCounted_cost n [] eqs
  simp only [List.length_nil, Nat.zero_add] at hb
  simp only [parameterizeCounted, equationBasisCounted_result]
  split
  · omega
  · rename_i basis h
    have hl := equationBasis_length [] eqs basis h
    simp only [List.length_nil, Nat.zero_add] at hl
    have hf := Nat.mul_le_mul_left n (Nat.mul_le_mul_right ((n + 1 + 2)^2)
      (Nat.add_le_add_right hl 3))
    simp only [eliminationCharge]
    omega


/-- Run the same parameterization as preprocessing and retain its bit
    charge. The canonicalization and residual construction operations
    keep separate accounts. -/
def preprocessEliminationCounted (input : CNF) : Except String Preprocessed × Nat :=
  if (sortedCNF input).any (fun row => row.length > 3) then
    (.error "Expected width-at-most-three CNF", 0)
  else
    let f := canonicalInput input
    let vars := occurringVars f
    let parity := extractParities f
    let equations := parity.2.map fun (vs, rhs) => (parityMask vars vs, rhs)
    let counted := parameterizeCounted vars.length equations
    let result := match counted.1 with
      | none => .ok .contradictory
      | some forms => (compileResidual vars forms parity.1).map fun formula =>
        .residual vars.length (normalize formula)
    (result, counted.2)

theorem preprocessEliminationCounted_result (input : CNF) :
    (preprocessEliminationCounted input).1 = preprocess input := by
  simp only [preprocessEliminationCounted, preprocess, parameterizeCounted_result, finishPreprocess]
  split <;> rfl

/-- Polynomial accounting envelope expressed in terms of the original
    number of clauses. -/
def preprocessingEliminationLimit (clauses : Nat) : Nat :=
  2 * clauses * ((3 * clauses + 3)^2 * (4 * clauses + 4)) + 1 +
    3 * clauses * ((2 * clauses + 3) * (3 * clauses + 3)^2)

theorem preprocessingEliminationLimit_mono {a b : Nat} (h : a ≤ b) :
    preprocessingEliminationLimit a ≤ preprocessingEliminationLimit b := by
  unfold preprocessingEliminationLimit
  have h2 := Nat.mul_le_mul_left 2 h
  have h3 := Nat.mul_le_mul_left 3 h
  have h4 := Nat.mul_le_mul_left 4 h
  have hw := Nat.pow_le_pow_left (Nat.add_le_add_right h3 3) 2
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul h2 (Nat.mul_le_mul hw (Nat.add_le_add_right h4 4))) 1)
    (Nat.mul_le_mul h3 (Nat.mul_le_mul (Nat.add_le_add_right h2 3) hw))

theorem preprocessEliminationCounted_cost (input : CNF) :
    (preprocessEliminationCounted input).2 ≤ preprocessingEliminationLimit input.length := by
  dsimp only [preprocessEliminationCounted]
  split
  · omega
  · rename_i hwidth
    let f := canonicalInput input
    let vars := occurringVars f
    let parity := extractParities f
    let equations := parity.2.map fun (vs, rhs) => (parityMask vars vs, rhs)
    have hw : vars.length ≤ 3 * input.length := by
      apply canonical_dimension_le input
      intro r hr
      exact Nat.le_of_not_gt (fun hgt => hwidth (List.any_eq_true.mpr ⟨r, hr, by simp [hgt]⟩))
    have hq : equations.length ≤ 2 * input.length := by
      simp only [equations, List.length_map]
      exact Nat.le_trans (extractParities_equations_le _) (Nat.mul_le_mul_left _ (canonicalInput_length _))
    have h := parameterizeCounted_cost vars.length equations
    change (parameterizeCounted vars.length equations).2 ≤ preprocessingEliminationLimit input.length
    apply Nat.le_trans h
    unfold preprocessingEliminationLimit
    have hp : (vars.length + 1 + 2)^2 ≤ (3 * input.length + 3)^2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul hq (Nat.mul_le_mul hp (by omega))) 1)
      (Nat.mul_le_mul hw (Nat.mul_le_mul (Nat.add_le_add_right hq 3) hp))

/-- The dot product loop performs one pair of indexed reads per position.
    The charge includes extracting the bit positions and folding parity. -/
def dotCounted (wordBits n : Nat) (s : Env) (w : Word) : Bool × Nat :=
  (dot n s w, n * (wordBits + 2)^2)

/-- Construct each quotient key by running the executable's dot-product
    and shift/add fold. Count both operations at each coordinate. -/
def packCounted (wordBits keyBits : Nat) (value : Word) : List Word → Word × Nat
  | [] => (0, 0)
  | w :: ws =>
    let tail := packCounted wordBits keyBits value ws
    let bit := dotCounted wordBits (w.log2 + 1) (fun i => value.testBit i) w
    ((tail.1 <<< 1) + (if bit.1 then 1 else 0),
      tail.2 + bit.2 + 2 * (wordBits + keyBits + 2)^2)

theorem packCounted_result (wordBits keyBits : Nat) (value : Word) (coordinates : List Word) :
    (packCounted wordBits keyBits value coordinates).1 = pack coordinates value := by
  induction coordinates with
  | nil => rfl
  | cons w ws ih => simp only [packCounted, dotCounted, ih]; rfl

theorem packCounted_cost (wordBits keyBits : Nat) (value : Word) (coordinates : List Word)
    (h : ∀ w ∈ coordinates, w < 2^wordBits) :
    (packCounted wordBits keyBits value coordinates).2 ≤
      coordinates.length * ((wordBits + 1) * (wordBits + 2)^2 + 2 * (wordBits + keyBits + 2)^2) := by
  induction coordinates with
  | nil => simp [packCounted]
  | cons w ws ih =>
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hw := h w (by simp)
    have hn : w.log2 + 1 ≤ wordBits + 1 := by
      by_cases he : w = 0
      · simp [he]
      · have := (Nat.log2_lt he).mpr hw
        omega
    have hd := Nat.mul_le_mul_right ((wordBits + 2)^2) hn
    let step := (wordBits + 1) * (wordBits + 2)^2 + 2 * (wordBits + keyBits + 2)^2
    change (packCounted wordBits keyBits value ws).2 + (w.log2 + 1) * (wordBits + 2)^2 +
      2 * (wordBits + keyBits + 2)^2 ≤ (ws.length + 1) * step
    have hr : (ws.length + 1) * step = ws.length * step + step := by rw [Nat.add_mul, Nat.one_mul]
    rw [hr]
    change (packCounted wordBits keyBits value ws).2 ≤ ws.length * step at ht
    dsimp only [step] at *
    omega


/-- A metered fold that uses the same insertion as the executable span basis. -/
private def spanFoldCounted (width : Nat) (b : Basis) : List Word → Basis × Nat
  | [] => (b, 0)
  | w :: ws =>
    let inserted := insertCounted width width b ⟨w, 0⟩
    let tail := spanFoldCounted width inserted.1.1 ws
    (tail.1, inserted.2 + tail.2)

private theorem spanFoldCounted_result (width : Nat) (b : Basis) (words : List Word) :
    (spanFoldCounted width b words).1 = words.foldl (fun b w => (insert b ⟨w, 0⟩).1) b := by
  induction words generalizing b with
  | nil => rfl
  | cons w ws ih => simp only [spanFoldCounted, insertCounted_result, List.foldl_cons, ih]

private theorem spanFoldCounted_length (width : Nat) (b : Basis) (words : List Word) :
    (spanFoldCounted width b words).1.length ≤ b.length + words.length := by
  induction words generalizing b with
  | nil => simp [spanFoldCounted]
  | cons w ws ih =>
    have hi := insert_length b ⟨w, 0⟩
    have hh := ih (insert b ⟨w, 0⟩).1
    simp only [spanFoldCounted, insertCounted_result, List.length_cons]
    omega

private theorem spanFoldCounted_cost (width : Nat) (b : Basis) (words : List Word) :
    (spanFoldCounted width b words).2 ≤
      words.length * (eliminationCharge width width * (2 * (b.length + words.length) + 3)) := by
  induction words generalizing b with
  | nil => simp [spanFoldCounted]
  | cons w ws ih =>
    let n := b.length + (w :: ws).length
    let step := eliminationCharge width width * (2 * n + 3)
    let next := (insert b ⟨w, 0⟩).1
    have hnext : next.length ≤ b.length + 1 := insert_length b ⟨w, 0⟩
    have hs : (insertCounted width width b ⟨w, 0⟩).2 ≤ step :=
      Nat.le_trans (insertCounted_cost width width b ⟨w, 0⟩)
        (Nat.mul_le_mul_left _ (by simp only [n, List.length_cons]; omega))
    have ht : (spanFoldCounted width next ws).2 ≤ ws.length * step :=
      Nat.le_trans (ih next) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (by simp only [n, List.length_cons]; omega)))
    change (spanFoldCounted width b (w :: ws)).2 ≤ (w :: ws).length * step
    simp only [spanFoldCounted, insertCounted_result, List.length_cons, Nat.add_mul, Nat.one_mul]
    change (insertCounted width width b ⟨w, 0⟩).2 + (spanFoldCounted width next ws).2 ≤ _
    omega

private def intersectStepCounted (width : Nat) (state : Basis × Basis) (w : Word) :
    (Basis × Basis) × Nat :=
  let extend := insertCounted width width state.1 ⟨w, w⟩
  let here := extend.2 + eliminationCharge width width
  let row := extend.1.2
  if row.vector == 0 then
    let shared := insertCounted width width state.2 ⟨row.tag, 0⟩
    ((extend.1.1, shared.1.1), here + shared.2)
  else ((extend.1.1, state.2), here)

private theorem intersectStepCounted_result (width : Nat) (state : Basis × Basis) (w : Word) :
    (intersectStepCounted width state w).1 = intersectStep state w := by
  rcases state with ⟨a, b⟩
  simp only [intersectStepCounted, intersectStep, insertCounted_result]
  split <;> rfl

private theorem intersectStep_lengths (state : Basis × Basis) (w : Word) :
    (intersectStep state w).1.length ≤ state.1.length + 1 ∧
    (intersectStep state w).2.length ≤ state.2.length + 1 := by
  rcases state with ⟨a, b⟩
  simp only [intersectStep]
  split
  · exact ⟨insert_length _ _, insert_length _ _⟩
  · exact ⟨insert_length _ _, Nat.le_succ _⟩

private theorem intersectStepCounted_cost (width : Nat) (state : Basis × Basis) (w : Word)
    (n : Nat) (h₁ : state.1.length ≤ n) (h₂ : state.2.length ≤ n) :
    (intersectStepCounted width state w).2 ≤
      eliminationCharge width width * (4 * n + 7) := by
  let unit := eliminationCharge width width
  have bound (b : Basis) (r : Row) (h : b.length ≤ n) :
      (insertCounted width width b r).2 ≤ unit * (2 * n + 3) :=
    Nat.le_trans (insertCounted_cost width width b r) (Nat.mul_le_mul_left _ (by omega))
  have hu := bound state.1 ⟨w, w⟩ h₁
  have hs := bound state.2 ⟨(insertCounted width width state.1 ⟨w, w⟩).1.2.tag, 0⟩ h₂
  have hsum : unit * (2 * n + 3) + unit + unit * (2 * n + 3) = unit * (4 * n + 7) := by
    calc
      _ = unit * ((2 * n + 3) + 1 + (2 * n + 3)) := by simp only [Nat.mul_add, Nat.mul_one]
      _ = _ := by congr 1; omega
  simp only [intersectStepCounted]
  change _ ≤ unit * (4 * n + 7)
  rw [← hsum]
  split <;> omega

private def intersectFoldCounted (width : Nat) (state : Basis × Basis) :
    List Word → (Basis × Basis) × Nat
  | [] => (state, 0)
  | w :: ws =>
    let step := intersectStepCounted width state w
    let tail := intersectFoldCounted width step.1 ws
    (tail.1, step.2 + tail.2)

private theorem intersectFoldCounted_result (width : Nat) (state : Basis × Basis) (ws : List Word) :
    (intersectFoldCounted width state ws).1 = ws.foldl intersectStep state := by
  induction ws generalizing state with
  | nil => rfl
  | cons w ws ih => simp [intersectFoldCounted, intersectStepCounted_result, ih]

private theorem intersectFoldCounted_cost (width : Nat) (state : Basis × Basis) (ws : List Word)
    (n : Nat) (h₁ : state.1.length + ws.length ≤ n) (h₂ : state.2.length + ws.length ≤ n) :
    (intersectFoldCounted width state ws).2 ≤
      ws.length * (eliminationCharge width width * (4 * n + 7)) := by
  induction ws generalizing state with
  | nil => simp [intersectFoldCounted]
  | cons w ws ih =>
    have h := intersectStep_lengths state w
    have hs := intersectStepCounted_cost width state w n (by omega) (by omega)
    have ht := ih (intersectStep state w) (by simp only [List.length_cons] at h₁; omega)
      (by simp only [List.length_cons] at h₂; omega)
    simp only [intersectFoldCounted, intersectStepCounted_result, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Meter the intersection used by cut-rank computation and quotient joins.
    The rank-sized basis is obtained using the executable elimination. -/
def intersectionCounted (width : Nat) (left right : List Word) : List Word × Nat :=
  let initial := spanFoldCounted width [] right
  let reduced := intersectFoldCounted width (initial.1, []) left
  (vectors reduced.1.2, initial.2 + reduced.2 + (left.length + right.length + 1))

theorem intersectionCounted_result (width : Nat) (left right : List Word) :
    (intersectionCounted width left right).1 = intersection left right := by
  simp [intersectionCounted, intersectFoldCounted_result, spanFoldCounted_result, spanBasis, intersection]

theorem intersectionCounted_cost (width : Nat) (left right : List Word) :
    (intersectionCounted width left right).2 ≤
      let rows := left.length + right.length
      rows * ((width + width + 2)^2 * (4 * rows + 7)) + rows + 1 := by
  let rows := left.length + right.length
  let step := eliminationCharge width width * (4 * rows + 7)
  let b := (spanFoldCounted width [] right).1
  have hb : b.length ≤ right.length := by simpa [b] using spanFoldCounted_length width [] right
  have hr : (spanFoldCounted width [] right).2 ≤ right.length * step := by
    apply Nat.le_trans (spanFoldCounted_cost width [] right)
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    simp only [rows, List.length_nil, Nat.zero_add]
    omega
  have hl := intersectFoldCounted_cost width (b, []) left rows
    (show b.length + left.length ≤ rows by dsimp [rows]; omega)
    (show [].length + left.length ≤ rows by dsimp [rows]; omega)
  change (spanFoldCounted width [] right).2 + (intersectFoldCounted width (b, []) left).2 +
    (rows + 1) ≤ rows * step + rows + 1
  change (intersectFoldCounted width (b, []) left).2 ≤ left.length * step at hl
  dsimp only [rows]
  rw [Nat.add_mul]
  omega


private theorem intersectFoldCounted_sharedLength (width : Nat) (state : Basis × Basis)
    (ws : List Word) :
    (intersectFoldCounted width state ws).1.2.length ≤ state.2.length + ws.length := by
  induction ws generalizing state with
  | nil => simp [intersectFoldCounted]
  | cons w ws ih =>
    have hs := (intersectStep_lengths state w).2
    have ht := ih (intersectStep state w)
    simp only [intersectFoldCounted, intersectStepCounted_result, List.length_cons]
    omega

theorem intersection_length_le_left (left right : List Word) :
    (intersection left right).length ≤ left.length := by
  rw [← intersectionCounted_result 0]
  simpa only [intersectionCounted, vectors, List.length_map, List.length_nil, Nat.zero_add]
    using intersectFoldCounted_sharedLength 0 ((spanFoldCounted 0 [] right).1, []) left

/-- Meter extraction of a cut rank, including the length scan after Gaussian
    elimination. -/
def cutRankCounted (width : Nat) (left right : List Word) : Nat × Nat :=
  let counted := intersectionCounted width left right
  (counted.1.length, counted.2 + counted.1.length + 1)

theorem cutRankCounted_result (width : Nat) (left right : List Word) :
    (cutRankCounted width left right).1 = cutRank left right := by
  simp only [cutRankCounted, intersectionCounted_result, cutRank]

theorem cutRankCounted_cost (width : Nat) (left right : List Word) :
    (cutRankCounted width left right).2 ≤
      let rows := left.length + right.length
      rows * ((width + width + 2)^2 * (4 * rows + 7)) + 2 * rows + 2 := by
  have hc := intersectionCounted_cost width left right
  have hl := intersection_length_le_left left right
  simp only [cutRankCounted, intersectionCounted_result]
  dsimp only at hc ⊢
  omega


/-- Per-coordinate bit charge for packing quotient keys. -/
def packingStepLimit (wordBits keyBits : Nat) : Nat :=
  (wordBits + 1) * (wordBits + 2)^2 + 2 * (wordBits + keyBits + 2)^2

private theorem packCounted_cost_independent (w k : Nat) (xs : List Word) (x : Word) :
    (packCounted w k x xs).2 = (packCounted w k 0 xs).2 := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp only [packCounted, dotCounted, ih]

/-- Meter key construction in the actual join. Charge two compatibility
    keys and one possible output key per Cartesian pair, as well as the
    shift and OR that assemble an output row. Coordinate extraction and
    comparisons are separate charges. -/
def joinPackingCounted (a b : Message) (cut : List Word) : Except String (List Word) × Nat :=
  let common := intersection a.boundary b.boundary
  let leftWidth := a.boundary.length
  let rightWidth := b.boundary.length
  let wordBits := leftWidth + rightWidth
  match common.mapM (coordinates (taggedBasis a.boundary)) with
  | .error msg => (.error msg, 0)
  | .ok lhs => match common.mapM (coordinates (taggedBasis b.boundary)) with
    | .error msg => (.error msg, 0)
    | .ok rhs => match cut.mapM (coordinates (taggedBasis (a.boundary ++ b.boundary))) with
      | .error msg => (.error msg, 0)
      | .ok out =>
        let pairs := compatiblePairs a.rows b.rows
          (fun x => (packCounted wordBits common.length x lhs).1)
          (fun y => (packCounted wordBits common.length y rhs).1)
        let packed := pairs.map fun (x, y) =>
          (packCounted wordBits cut.length (x ||| (y <<< leftWidth)) out).1
        let pairCharge :=
          (packCounted wordBits common.length 0 lhs).2 +
          (packCounted wordBits common.length 0 rhs).2 +
          (packCounted wordBits cut.length 0 out).2 + 2 * (wordBits + 2)^2
        (.ok packed, a.rows.length * b.rows.length * pairCharge)

theorem joinPackingCounted_result (a b : Message) (cut : List Word) :
    (joinPackingCounted a b cut).1 = joinCandidates a b cut := by
  dsimp only [joinPackingCounted, joinCandidates]
  split <;> rename_i h₁ <;> simp only [h₁, bind, Except.bind]
  split <;> rename_i h₂ <;> simp only [h₂]
  split <;> rename_i h₃ <;> simp only [h₃, packCounted_result, pure, Except.pure]

theorem packingStepLimit_mono {w₁ w₂ k₁ k₂ : Nat} (hw : w₁ ≤ w₂) (hk : k₁ ≤ k₂) :
    packingStepLimit w₁ k₁ ≤ packingStepLimit w₂ k₂ := by
  exact Nat.add_le_add
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

theorem joinPackingCounted_cost (a b : Message) (cut : List Word) (cap : Nat)
    (ha : a.boundary.length ≤ cap) (hb : b.boundary.length ≤ cap) (hc : cut.length ≤ cap)
    (hra : a.rows.length ≤ 2^cap) (hrb : b.rows.length ≤ 2^cap) :
    (joinPackingCounted a b cut).2 ≤ (2^cap)^2 *
      (3 * cap * packingStepLimit (2 * cap) cap + 2 * (2 * cap + 2)^2) := by
  let common := intersection a.boundary b.boundary
  let wordBits := a.boundary.length + b.boundary.length
  have hw : wordBits ≤ 2 * cap := by dsimp [wordBits]; omega
  have hm : common.length ≤ cap :=
    Nat.le_trans (intersection_length_le_left a.boundary b.boundary) ha
  have mapCharge (base source keys : List Word) (hbase : base.length ≤ wordBits)
      (hs : source.length ≤ cap) (h : source.mapM (coordinates (taggedBasis base)) = .ok keys) :
      (packCounted wordBits source.length 0 keys).2 ≤ cap * packingStepLimit (2 * cap) cap := by
    obtain ⟨hlen, hbits⟩ := coordinates_list_width _ _ _ _ h (taggedBasis_tag_width base)
    have hp := packCounted_cost wordBits source.length 0 keys
      (fun w hw => Nat.lt_of_lt_of_le (hbits w hw) (Nat.pow_le_pow_right (by decide) hbase))
    change (packCounted wordBits source.length 0 keys).2 ≤
      keys.length * packingStepLimit wordBits source.length at hp
    apply Nat.le_trans hp
    exact Nat.mul_le_mul (by omega) (packingStepLimit_mono hw hs)
  have hr : a.rows.length * b.rows.length ≤ (2^cap)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul hra hrb
  have hs := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right hw 2) 2)
  dsimp only [joinPackingCounted]
  split
  · simp
  · rename_i lhs hl
    split
    · simp
    · rename_i rhs hrr
      split
      · simp
      · rename_i out ho
        have kl := mapCharge a.boundary common lhs (by dsimp [wordBits]; omega) hm hl
        have kr := mapCharge b.boundary common rhs (by dsimp [wordBits]; omega) hm hrr
        have ko := mapCharge (a.boundary ++ b.boundary) cut out (by simp [wordBits]) hc ho
        apply Nat.mul_le_mul hr
        rw [Nat.mul_assoc]
        change (packCounted wordBits common.length 0 lhs).2 +
          (packCounted wordBits common.length 0 rhs).2 +
          (packCounted wordBits cut.length 0 out).2 + 2 * (wordBits + 2)^2 ≤ _
        omega


def QuotientTree.packingCost : QuotientTree → Nat
  | .leaf _ _ => 0
  | .join a b cut =>
    a.packingCost + match evaluateQuotient a with
    | .error _ => 0
    | .ok ma =>
      b.packingCost + match evaluateQuotient b with
      | .error _ => 0
      | .ok mb => (joinPackingCounted ma mb cut).2

def packingJoinLimit (cap : Nat) : Nat :=
  3 * cap * packingStepLimit (2 * cap) cap + 2 * (2 * cap + 2)^2

theorem packingJoinLimit_mono {a b : Nat} (h : a ≤ b) :
    packingJoinLimit a ≤ packingJoinLimit b := by
  unfold packingJoinLimit
  have h₂ := Nat.mul_le_mul_left 2 h
  exact Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) (packingStepLimit_mono h₂ h))
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right h₂ 2) 2))

theorem QuotientTree.packingCost_le (t : QuotientTree) (cap : Nat) (h : t.within cap) :
    t.packingCost ≤ t.nodes * ((2^cap)^2 * packingJoinLimit cap) := by
  induction t with
  | leaf => simp [packingCost]
  | join a b cut ia ib =>
    let step := (2^cap)^2 * packingJoinLimit cap
    have h₁ : a.packingCost ≤ a.nodes * step := ia h.2.1
    have h₂ : b.packingCost ≤ b.nodes * step := ib h.2.2
    change _ ≤ (a.nodes + b.nodes + 1) * step
    simp only [packingCost, Nat.add_mul, Nat.one_mul]
    cases ha : evaluateQuotient a with
    | error msg => simp only [Nat.add_zero]; omega
    | ok ma =>
      cases hb : evaluateQuotient b with
      | error msg => simp only [Nat.add_zero]; omega
      | ok mb =>
        have sa := evaluate_rows_bound a ma ha
        have sb := evaluate_rows_bound b mb hb
        have wa := a.cut_le cap h.2.1
        have wb := b.cut_le cap h.2.2
        have hj : (joinPackingCounted ma mb cut).2 ≤ step :=
          joinPackingCounted_cost ma mb cut cap (sa.1 ▸ wa) (sb.1 ▸ wb) h.1
            (Nat.le_trans sa.2 (Nat.pow_le_pow_right (by decide) wa))
            (Nat.le_trans sb.2 (Nat.pow_le_pow_right (by decide) wb))
        change a.packingCost + (b.packingCost + (joinPackingCounted ma mb cut).2) ≤ _
        omega

def Plan.quotientPackingCost : Plan → Nat
  | .constant _ | .binary _ => 0
  | .quotient _ _ tree => tree.packingCost
  | .product a b .. | .guard a b .. => a.quotientPackingCost + b.quotientPackingCost

theorem Plan.quotientPackingCost_le (p : Plan) (cap : Nat) (hcap : p.quotientBounded cap)
    (hpaid : p.accounting.paid = true) :
    p.quotientPackingCost ≤ p.accounting.credit * (2 * ((2^cap)^2 * packingJoinLimit cap)) := by
  induction p with
  | constant => simp [quotientPackingCost]
  | binary => simp [quotientPackingCost]
  | quotient _ f t =>
    obtain ⟨ht, hf⟩ := hcap
    have len (f : Formula) : f.length ≤ Accounting.mass f := by
      induction f with
      | nil => simp [Accounting.mass]
      | cons r rest ih => simp only [Accounting.mass, List.length_cons]; omega
    have hm := len f
    have hn := t.nodes_eq
    rw [hf] at hn
    have hbound : t.nodes ≤ 2 * Accounting.budget f := by unfold Accounting.budget; omega
    exact Nat.le_trans (t.packingCost_le cap ht)
      (by change t.nodes * ((2^cap)^2 * packingJoinLimit cap) ≤
          Accounting.budget f * (2 * ((2^cap)^2 * packingJoinLimit cap))
          rw [← Nat.mul_assoc (Accounting.budget f) 2, Nat.mul_comm (Accounting.budget f) 2]
          exact Nat.mul_le_mul_right _ hbound)
  | product a b credit fa fb ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hpaid
    have hsum := Nat.add_le_add (ia hcap.1 hpaid.1.1) (ib hcap.2 hpaid.1.2)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hpaid.2)
  | guard a b credit word ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hpaid
    have hsum := Nat.add_le_add (ia hcap.1 hpaid.1.1) (ib hcap.2 hpaid.1.2)
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hpaid.2)

theorem Plan.log_rank_quotientPackingCost (p : Plan) (inputBits factor rootBudget : Nat)
    (hcap : p.quotientBounded (factor * (inputBits + 1).log2)) (hpaid : p.accounting.paid = true)
    (hroot : p.accounting.credit ≤ rootBudget) :
    p.quotientPackingCost ≤ rootBudget *
      (2 * ((inputBits + 1)^(factor * 2) * packingJoinLimit (factor * (inputBits + 1)))) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (p.quotientPackingCost_le _ hcap hpaid)
    (Nat.mul_le_mul hroot (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (capped_width inputBits factor) 2)
      (packingJoinLimit_mono (Nat.mul_le_mul_left _ (Nat.log2_le_self _))))))

end GuardedPooling.Affine
