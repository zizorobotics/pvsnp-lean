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
def eliminationCharge (vectorBits tagBits : Nat) : Nat :=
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


private def reduceAllCounted (width : Nat) (basis : Basis) : List Word → Bool × Nat
  | [] => (true, 0)
  | w :: ws =>
    let row := reduceMetered width width basis ⟨w, 0⟩
    let charge := row.2 + (width + 1)
    if row.1.vector == 0 then
      let rest := reduceAllCounted width basis ws
      (rest.1, charge + rest.2)
    else (false, charge)

private theorem reduceAllCounted_result (width : Nat) (basis : Basis) (ws : List Word) :
    (reduceAllCounted width basis ws).1 = ws.all (fun w => (reduce basis ⟨w, 0⟩).vector == 0) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [reduceAllCounted, reduceMetered_result, List.all_cons]
    cases (reduce basis ⟨w, 0⟩).vector == 0 <;> simp [ih]

private theorem reduceAllCounted_cost (width : Nat) (basis : Basis) (ws : List Word) :
    (reduceAllCounted width basis ws).2 ≤
      ws.length * (basis.length * (1 + width + width) + (width + 1)) := by
  induction ws with
  | nil => simp [reduceAllCounted]
  | cons w ws ih =>
    have hw := reduceMetered_cost width width basis ⟨w, 0⟩
    simp only [reduceAllCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

private def inclusionCharge (width : Nat) (a b : List Word) : Bool × Nat :=
  let basis := spanFoldCounted width [] b
  let checked := reduceAllCounted width basis.1 a
  (checked.1, basis.2 + checked.2)

private theorem inclusionCharge_result (width : Nat) (a b : List Word) :
    (inclusionCharge width a b).1 = spanIncludes a b := by
  simp [inclusionCharge, reduceAllCounted_result, spanFoldCounted_result, spanIncludes, spanBasis]

def inclusionLimit (width size : Nat) : Nat :=
  size * (eliminationCharge width width * (2 * size + 3)) +
    size * (size * (1 + width + width) + (width + 1))

private theorem inclusionCharge_le (width : Nat) (a b : List Word) (size : Nat)
    (ha : a.length ≤ size) (hb : b.length ≤ size) :
    (inclusionCharge width a b).2 ≤ inclusionLimit width size := by
  let basis := spanFoldCounted width [] b
  have hbasis : basis.1.length ≤ size :=
    Nat.le_trans (by simpa [basis] using spanFoldCounted_length width [] b) hb
  unfold inclusionLimit
  apply Nat.add_le_add
  · apply Nat.le_trans (spanFoldCounted_cost width [] b)
    apply Nat.mul_le_mul hb
    apply Nat.mul_le_mul_left
    simp only [List.length_nil, Nat.zero_add]
    omega
  · apply Nat.le_trans (reduceAllCounted_cost width basis.1 a)
    exact Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul_right _ hbasis) _)

private def validationSpanCounted (n : Nat) (cut localForms exterior : List Word) : Bool × Nat :=
  let shared := intersectionCounted n localForms exterior
  let forward := inclusionCharge n cut shared.1
  if forward.1 then
    let reverse := inclusionCharge n shared.1 cut
    (reverse.1, shared.2 + forward.2 + reverse.2)
  else (false, shared.2 + forward.2)

private theorem validationSpanCounted_result (n : Nat) (cut localForms exterior : List Word) :
    (validationSpanCounted n cut localForms exterior).1 =
      spanEqual cut (intersection localForms exterior) := by
  simp only [validationSpanCounted, intersectionCounted_result, inclusionCharge_result, spanEqual]
  cases spanIncludes cut (intersection localForms exterior) <;> rfl

/-- Algebraic work at one quotient validation node. -/
def quotientValidationNodeLimit (width size : Nat) : Nat :=
  size * (eliminationCharge width width * (4 * size + 7)) + size + 1 +
    2 * inclusionLimit width size

private theorem validationSpanCounted_le (n : Nat) (cut localForms exterior : List Word) (size : Nat)
    (hc : cut.length ≤ size) (hf : localForms.length + exterior.length ≤ size) :
    (validationSpanCounted n cut localForms exterior).2 ≤ quotientValidationNodeLimit n size := by
  let shared := intersectionCounted n localForms exterior
  have hs : shared.1.length ≤ size := by
    dsimp only [shared]
    rw [intersectionCounted_result]
    exact Nat.le_trans (intersection_length_le_left _ _) (by omega)
  have hi : shared.2 ≤ size * (eliminationCharge n n * (4 * size + 7)) + size + 1 := by
    apply Nat.le_trans (intersectionCounted_cost _ _ _)
    apply Nat.add_le_add_right
    apply Nat.add_le_add _ hf
    exact Nat.mul_le_mul hf (Nat.mul_le_mul_left _ (by omega))
  have hfor := inclusionCharge_le n cut shared.1 size hc hs
  have hrev := inclusionCharge_le n shared.1 cut size hs hc
  unfold validationSpanCounted quotientValidationNodeLimit
  change (if (inclusionCharge n cut shared.1).1 then
    ((inclusionCharge n shared.1 cut).1, shared.2 + (inclusionCharge n cut shared.1).2 +
      (inclusionCharge n shared.1 cut).2)
    else (false, shared.2 + (inclusionCharge n cut shared.1).2)).2 ≤ _
  split <;> omega

/-- Meter the intersection and span checks in quotient certificate
validation. Preserve the validator's left-to-right short-circuit order. -/
def QuotientTree.validateAlgebraCounted (n : Nat) (exterior : List Word) :
    QuotientTree → Bool × Nat
  | .leaf clause cut =>
    if decide (clause.length ≤ 3) && clause.all (fun l => l.1 < 2 ^ n) then
      validationSpanCounted n cut (forms [clause]) exterior
    else (false, 0)
  | .join a b cut =>
    let fa := forms a.formula
    let fb := forms b.formula
    let shared := validationSpanCounted n cut (fa ++ fb) exterior
    if shared.1 then
      let left := a.validateAlgebraCounted n (fb ++ exterior)
      if left.1 then
        let right := b.validateAlgebraCounted n (fa ++ exterior)
        (right.1, shared.2 + left.2 + right.2)
      else (false, shared.2 + left.2)
    else (false, shared.2)

theorem QuotientTree.validateAlgebraCounted_result (t : QuotientTree) (n : Nat) (exterior : List Word) :
    (t.validateAlgebraCounted n exterior).1 = t.validate n exterior := by
  induction t generalizing exterior with
  | leaf clause cut =>
    simp only [validateAlgebraCounted, validate]
    cases decide (clause.length ≤ 3) && clause.all (fun l => l.1 < 2^n) <;>
      simp [validationSpanCounted_result]
  | join a b cut ia ib =>
    simp only [validateAlgebraCounted, validate, validationSpanCounted_result, ia, ib]
    cases spanEqual cut (intersection (forms a.formula ++ forms b.formula) exterior) <;>
      cases a.validate n (forms b.formula ++ exterior) <;> rfl

private theorem forms_length_mass (f : Formula) : (forms f).length ≤ Accounting.mass f := by
  have h (rows : Formula) : (rows.flatMap fun row => row.map Prod.fst).length ≤ Accounting.mass rows := by
    induction rows with
    | nil => simp [Accounting.mass]
    | cons row rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, Accounting.mass]
      omega
  exact Nat.le_trans (eraseDups_length_le _) (Nat.le_trans (List.length_filter_le ..) (h f))

private theorem validationMass_append (a b : Formula) :
    Accounting.mass (a ++ b) = Accounting.mass a + Accounting.mass b := by
  induction a with
  | nil => simp [Accounting.mass]
  | cons x xs ih => simp [Accounting.mass, ih, Nat.add_assoc]

theorem QuotientTree.validateAlgebraCounted_cost (t : QuotientTree) (n cap size : Nat)
    (exterior : List Word) (ht : t.within cap) (hc : cap ≤ size)
    (hf : Accounting.mass t.formula + exterior.length ≤ size) :
    (t.validateAlgebraCounted n exterior).2 ≤ t.nodes * quotientValidationNodeLimit n size := by
  induction t generalizing exterior with
  | leaf clause cut =>
    have hforms := forms_length_mass [clause]
    have hcheck := validationSpanCounted_le n cut (forms [clause]) exterior size
      (Nat.le_trans ht hc) (by change Accounting.mass [clause] + exterior.length ≤ size at hf; omega)
    simp only [validateAlgebraCounted, nodes, Nat.one_mul]
    split <;> omega
  | join a b cut ia ib =>
    have ha := forms_length_mass a.formula
    have hb := forms_length_mass b.formula
    simp only [formula, validationMass_append] at hf
    have hs := validationSpanCounted_le n cut (forms a.formula ++ forms b.formula) exterior size
      (Nat.le_trans ht.1 hc) (by rw [List.length_append]; omega)
    have hl := ia (forms b.formula ++ exterior) ht.2.1 (by rw [List.length_append]; omega)
    have hr := ib (forms a.formula ++ exterior) ht.2.2 (by rw [List.length_append]; omega)
    simp only [validateAlgebraCounted, nodes, Nat.add_mul, Nat.one_mul]
    split
    · split <;> omega
    · omega



theorem quotientValidationNodeLimit_width_mono {a b : Nat} (h : a ≤ b) (size : Nat) :
    quotientValidationNodeLimit a size ≤ quotientValidationNodeLimit b size := by
  have hel : eliminationCharge a a ≤ eliminationCharge b b := by
    unfold eliminationCharge
    exact Nat.pow_le_pow_left (by omega) 2
  have hr : 1 + a + a ≤ 1 + b + b := by omega
  have hz : a + 1 ≤ b + 1 := by omega
  have hin : inclusionLimit a size ≤ inclusionLimit b size := by
    unfold inclusionLimit
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hel))
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hr) hz))
  unfold quotientValidationNodeLimit
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hel)) _) _) (Nat.mul_le_mul_left _ hin)

private def taggedFoldCounted (width tagBits : Nat) (basis : Basis) :
    List (Word × Nat) → Basis × Nat
  | [] => (basis, 0)
  | (w, i) :: rest =>
    let next := insertCounted width tagBits basis ⟨w, coordinate i⟩
    let tail := taggedFoldCounted width tagBits next.1.1 rest
    (tail.1, next.2 + eliminationCharge width tagBits + tail.2)

private theorem taggedFoldCounted_result (width tagBits : Nat) (b : Basis) (ws : List (Word × Nat)) :
    (taggedFoldCounted width tagBits b ws).1 =
      ws.foldl (fun basis (w, i) => (insert basis ⟨w, coordinate i⟩).1) b := by
  induction ws generalizing b with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨w, i⟩
    simp only [taggedFoldCounted, insertCounted_result, List.foldl_cons, ih]

private theorem taggedFoldCounted_length (width tagBits : Nat) (b : Basis) (ws : List (Word × Nat)) :
    (taggedFoldCounted width tagBits b ws).1.length ≤ b.length + ws.length := by
  induction ws generalizing b with
  | nil => simp [taggedFoldCounted]
  | cons head rest ih =>
    rcases head with ⟨w, i⟩
    have hn := insert_length b ⟨w, coordinate i⟩
    have hh := ih (insert b ⟨w, coordinate i⟩).1
    simp only [taggedFoldCounted, insertCounted_result, List.length_cons]
    omega

private theorem taggedFoldCounted_le (width tagBits : Nat) (b : Basis) (ws : List (Word × Nat))
    (size : Nat) (hs : b.length + ws.length ≤ size) :
    (taggedFoldCounted width tagBits b ws).2 ≤
      ws.length * (eliminationCharge width tagBits * (2 * size + 4)) := by
  induction ws generalizing b with
  | nil => simp [taggedFoldCounted]
  | cons head rest ih =>
    rcases head with ⟨w, i⟩
    let next := (insert b ⟨w, coordinate i⟩).1
    have hn : next.length ≤ b.length + 1 := insert_length _ _
    let unit := eliminationCharge width tagBits
    have hstep : (insertCounted width tagBits b ⟨w, coordinate i⟩).2 + unit ≤
        unit * (2 * size + 4) := by
      have hi := insertCounted_cost width tagBits b ⟨w, coordinate i⟩
      change (insertCounted width tagBits b ⟨w, coordinate i⟩).2 ≤
        unit * (2 * b.length + 3) at hi
      calc
        _ ≤ unit * (2 * b.length + 3) + unit := Nat.add_le_add_right hi _
        _ = unit * (2 * b.length + 3 + 1) := by simp only [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (by simp only [List.length_cons] at hs; omega)
    have ht := ih next (by simp only [List.length_cons] at hs; omega)
    simp only [taggedFoldCounted, insertCounted_result, List.length_cons, Nat.add_mul, Nat.one_mul]
    change (insertCounted width tagBits b ⟨w, coordinate i⟩).2 + unit +
      (taggedFoldCounted width tagBits next rest).2 ≤ _
    dsimp only [unit] at hstep ⊢
    omega

private def coordinatesCounted (width tagBits : Nat) (basis : Basis) :
    List Word → Except String (List Word) × Nat
  | [] => (.ok [], 0)
  | w :: rest =>
    let row := reduceMetered width tagBits basis ⟨w, 0⟩
    let charge := row.2 + (width + tagBits + 2)
    if row.1.vector == 0 then
      let next := coordinatesCounted width tagBits basis rest
      (next.1.map (row.1.tag :: ·), charge + next.2)
    else (.error "Form outside the computed span", charge)

private theorem coordinatesCounted_result (width tagBits : Nat) (basis : Basis) (ws : List Word) :
    (coordinatesCounted width tagBits basis ws).1 = ws.mapM (coordinates basis) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    by_cases h : (reduce basis ⟨w, 0⟩).vector = 0
    · simp [coordinatesCounted, reduceMetered_result, coordinates, h, ih, bind, Except.bind]
      cases rest.mapM (coordinates basis) <;> rfl
    · simp [coordinatesCounted, reduceMetered_result, coordinates, h, bind, Except.bind]

private theorem coordinatesCounted_le (width tagBits : Nat) (basis : Basis) (ws : List Word) :
    (coordinatesCounted width tagBits basis ws).2 ≤
      ws.length * (basis.length * (1 + width + tagBits) + (width + tagBits + 2)) := by
  induction ws with
  | nil => simp [coordinatesCounted]
  | cons w rest ih =>
    have h := reduceMetered_cost width tagBits basis ⟨w, 0⟩
    simp only [coordinatesCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

/-- Build the tagged basis and extract the coordinates using the solver's
lookup order, retaining the charge even on an unsuccessful lookup. -/
def taggedCoordinatesCounted (width : Nat) (base targets : List Word) :
    Except String (List Word) × Nat :=
  let tagBits := base.length
  let basis := taggedFoldCounted width tagBits [] base.zipIdx
  let lookups := coordinatesCounted width tagBits basis.1 targets
  (lookups.1, tagBits + basis.2 + lookups.2)

theorem taggedCoordinatesCounted_result (width : Nat) (base targets : List Word) :
    (taggedCoordinatesCounted width base targets).1 = targets.mapM (coordinates (taggedBasis base)) := by
  simp [taggedCoordinatesCounted, coordinatesCounted_result, taggedFoldCounted_result, taggedBasis]

def quotientCoordinatesLimit (width size : Nat) : Nat :=
  size + size * (eliminationCharge width size * (2 * size + 4)) +
    size * (size * (1 + width + size) + (width + size + 2))

theorem taggedCoordinatesCounted_cost (width size : Nat) (base targets : List Word)
    (hb : base.length ≤ size) (ht : targets.length ≤ size) :
    (taggedCoordinatesCounted width base targets).2 ≤ quotientCoordinatesLimit width size := by
  let basis := taggedFoldCounted width base.length [] base.zipIdx
  have hlen : basis.1.length ≤ size :=
    Nat.le_trans (by simpa [basis] using taggedFoldCounted_length width base.length [] base.zipIdx) hb
  have hpow : eliminationCharge width base.length ≤ eliminationCharge width size :=
    Nat.pow_le_pow_left (by omega) 2
  have hbase : basis.2 ≤ size * (eliminationCharge width size * (2 * size + 4)) := by
    apply Nat.le_trans (taggedFoldCounted_le width base.length [] base.zipIdx size (by simpa using hb))
    exact Nat.mul_le_mul (by simpa using hb) (Nat.mul_le_mul_right _ hpow)
  have hget : (coordinatesCounted width base.length basis.1 targets).2 ≤
      size * (size * (1 + width + size) + (width + size + 2)) := by
    apply Nat.le_trans (coordinatesCounted_le _ _ _ _)
    exact Nat.mul_le_mul ht (Nat.add_le_add (Nat.mul_le_mul hlen (by omega)) (by omega))
  unfold quotientCoordinatesLimit
  exact Nat.add_le_add (Nat.add_le_add hb hbase) hget



def intersectionLimit (width size : Nat) : Nat :=
  size * (eliminationCharge width width * (4 * size + 7)) + size + 1

private theorem intersectionCounted_le_size (width size : Nat) (a b : List Word)
    (h : a.length + b.length ≤ size) :
    (intersectionCounted width a b).2 ≤ intersectionLimit width size := by
  apply Nat.le_trans (intersectionCounted_cost _ _ _)
  unfold intersectionLimit
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ h
  exact Nat.mul_le_mul h (Nat.mul_le_mul_left _ (by omega))

/-- Reserve the intersection and three coordinate maps required before
a quotient join can pack or compare a row. The cost reserves each map
even when an earlier lookup fails. -/
def joinCoordinateSetupCost (n : Nat) (a b cut : List Word) : Nat :=
  let common := intersectionCounted n a b
  common.2 + (taggedCoordinatesCounted n a common.1).2 +
    (taggedCoordinatesCounted n b common.1).2 +
    (taggedCoordinatesCounted n (a ++ b) cut).2

def quotientSetupNodeLimit (width size : Nat) : Nat :=
  intersectionLimit width size + 3 * quotientCoordinatesLimit width size

private theorem joinCoordinateSetupCost_le (n size : Nat) (a b cut : List Word)
    (h : a.length + b.length ≤ size) (hc : cut.length ≤ size) :
    joinCoordinateSetupCost n a b cut ≤ quotientSetupNodeLimit n size := by
  have hi := intersectionCounted_le_size n size a b h
  have hs : (intersectionCounted n a b).1.length ≤ size := by
    rw [intersectionCounted_result]
    exact Nat.le_trans (intersection_length_le_left a b) (by omega)
  have ha := taggedCoordinatesCounted_cost n size a (intersectionCounted n a b).1 (by omega) hs
  have hb := taggedCoordinatesCounted_cost n size b (intersectionCounted n a b).1 (by omega) hs
  have hout := taggedCoordinatesCounted_cost n size (a ++ b) cut (by simpa using h) hc
  unfold joinCoordinateSetupCost quotientSetupNodeLimit
  dsimp only
  omega

/-- Reserve coordinate setup work at every quotient tree node. The leaf
width check runs before it attempts to build a tagged basis. -/
def QuotientTree.coordinateSetupCost (n : Nat) : QuotientTree → Nat
  | .leaf clause cut =>
    if clause.length ≤ 3 then (taggedCoordinatesCounted n (clause.map Prod.fst) cut).2 else 0
  | .join a b cut =>
    a.coordinateSetupCost n + b.coordinateSetupCost n + joinCoordinateSetupCost n a.cut b.cut cut

theorem QuotientTree.coordinateSetupCost_le (t : QuotientTree) (n cap : Nat) (ht : t.within cap) :
    t.coordinateSetupCost n ≤ t.nodes * quotientSetupNodeLimit n (2 * cap + 3) := by
  induction t with
  | leaf clause cut =>
    simp only [coordinateSetupCost, nodes, Nat.one_mul]
    split
    · rename_i hclause
      have hlen : (clause.map Prod.fst).length ≤ 2 * cap + 3 := by
        rw [List.length_map]
        omega
      have hcut : cut.length ≤ 2 * cap + 3 := by
        change cut.length ≤ cap at ht
        omega
      have hl := taggedCoordinatesCounted_cost n (2 * cap + 3) (clause.map Prod.fst) cut hlen hcut
      unfold quotientSetupNodeLimit
      omega
    · exact Nat.zero_le _
  | join a b cut ia ib =>
    have ha := a.cut_le cap ht.2.1
    have hb := b.cut_le cap ht.2.2
    have hc := ht.1
    have hj := joinCoordinateSetupCost_le n (2 * cap + 3) a.cut b.cut cut (by omega) (by omega)
    have hl := ia ht.2.1
    have hr := ib ht.2.2
    simp only [coordinateSetupCost, nodes, Nat.add_mul, Nat.one_mul]
    omega



private theorem quotientSetupNodeLimit_mono {a b x y : Nat} (hw : a ≤ b) (hs : x ≤ y) :
    quotientSetupNodeLimit a x ≤ quotientSetupNodeLimit b y := by
  have he : eliminationCharge a x ≤ eliminationCharge b y :=
    Nat.pow_le_pow_left (by omega) 2
  have hi : eliminationCharge a a ≤ eliminationCharge b b :=
    Nat.pow_le_pow_left (by omega) 2
  have hpart : quotientCoordinatesLimit a x ≤ quotientCoordinatesLimit b y := by
    unfold quotientCoordinatesLimit
    apply Nat.add_le_add (Nat.add_le_add hs (Nat.mul_le_mul hs (Nat.mul_le_mul he (by omega))))
    exact Nat.mul_le_mul hs (Nat.add_le_add (Nat.mul_le_mul hs (by omega)) (by omega))
  unfold quotientSetupNodeLimit intersectionLimit
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul hs (Nat.mul_le_mul hi (by omega))) hs) _)
    (Nat.mul_le_mul_left _ hpart)

def quotientPreparationNodeLimit (width size : Nat) : Nat :=
  quotientValidationNodeLimit width size + quotientSetupNodeLimit width (2 * size + 3)


/-- Reserve algebraic validation and coordinate setup work for all quotient certificates in a
plan. This upper bound also reserves work for branches skipped by the evaluator. -/
def Plan.quotientPreparationCost (n : Nat) : Plan → Nat
  | .constant _ | .binary _ => 0
  | .quotient _ _ tree => (tree.validateAlgebraCounted n []).2 + tree.coordinateSetupCost n
  | .product a b .. | .guard a b .. => a.quotientPreparationCost n + b.quotientPreparationCost n

theorem Plan.quotientPreparationCost_le (p : Plan) (n width cap size : Nat)
    (hn : n ≤ width) (hc : cap ≤ size) (hcap : p.quotientBounded cap)
    (hpaid : p.accounting.paid = true) (hbudget : p.accounting.credit ≤ size) :
    p.quotientPreparationCost n ≤ p.accounting.credit * (2 * quotientPreparationNodeLimit width size) := by
  induction p with
  | constant => simp [quotientPreparationCost]
  | binary => simp [quotientPreparationCost]
  | quotient _ f t =>
    obtain ⟨ht, hf⟩ := hcap
    have hm : Accounting.mass f ≤ Accounting.budget f := Nat.le_max_right _ _
    have hms : Accounting.mass t.formula + ([] : List Word).length ≤ size := by
      rw [hf, List.length_nil, Nat.add_zero]
      exact Nat.le_trans hm hbudget
    have hrows (f : Formula) : f.length ≤ Accounting.mass f := by
      induction f with
      | nil => simp [Accounting.mass]
      | cons row rest ih => simp only [List.length_cons, Accounting.mass]; omega
    have hnodes := t.nodes_eq
    rw [hf] at hnodes
    have hd : t.nodes ≤ 2 * Accounting.budget f := by have := hrows f; omega
    have hval := t.validateAlgebraCounted_cost n cap size [] ht hc hms
    have hsetup := t.coordinateSetupCost_le n cap ht
    have hlocal : (t.validateAlgebraCounted n []).2 + t.coordinateSetupCost n ≤
        t.nodes * quotientPreparationNodeLimit width size := by
      unfold quotientPreparationNodeLimit
      rw [Nat.mul_add]
      exact Nat.add_le_add
        (Nat.le_trans hval (Nat.mul_le_mul_left _ (quotientValidationNodeLimit_width_mono hn size)))
        (Nat.le_trans hsetup (Nat.mul_le_mul_left _ (quotientSetupNodeLimit_mono hn (by omega))))
    change (t.validateAlgebraCounted n []).2 + t.coordinateSetupCost n ≤
      Accounting.budget f * (2 * quotientPreparationNodeLimit width size)
    rw [← Nat.mul_assoc, Nat.mul_comm (Accounting.budget f) 2]
    exact Nat.le_trans hlocal (Nat.mul_le_mul_right _ hd)
  | product a b credit fa fb ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hpaid
    have hsum := Nat.add_le_add (ia hcap.1 hpaid.1.1 (by
        change credit ≤ size at hbudget; omega))
      (ib hcap.2 hpaid.1.2 (by change credit ≤ size at hbudget; omega))
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hpaid.2)
  | guard a b credit word ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hpaid
    have hsum := Nat.add_le_add (ia hcap.1 hpaid.1.1 (by
        change credit ≤ size at hbudget; omega))
      (ib hcap.2 hpaid.1.2 (by change credit ≤ size at hbudget; omega))
    rw [← Nat.add_mul] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hpaid.2)


private theorem validationMass_take_le (f : Formula) (k : Nat) :
    Accounting.mass (f.take k) ≤ Accounting.mass f := by
  have h := validationMass_append (f.take k) (f.drop k)
  rw [List.take_append_drop] at h
  omega

private theorem validationMass_drop_le (f : Formula) (k : Nat) :
    Accounting.mass (f.drop k) ≤ Accounting.mass f := by
  have h := validationMass_append (f.take k) (f.drop k)
  rw [List.take_append_drop] at h
  omega

/-- Meter the intersection for a cut queried by the quotient planner. -/
def groupBoundaryCounted (width : Nat) (f : Formula) (start count : Nat) : List Word × Nat :=
  intersectionCounted width (forms ((f.drop start).take count))
    (forms (f.take start ++ f.drop (start + count)))

theorem groupBoundaryCounted_result (width : Nat) (f : Formula) (start count : Nat) :
    (groupBoundaryCounted width f start count).1 = groupBoundary f start count := by
  simp [groupBoundaryCounted, intersectionCounted_result, groupBoundary, boundary]

theorem groupBoundaryCounted_le (width : Nat) (f : Formula) (start count : Nat) :
    (groupBoundaryCounted width f start count).2 ≤ intersectionLimit width (3 * Accounting.mass f) := by
  have hi := Nat.le_trans (forms_length_mass ((f.drop start).take count))
    (Nat.le_trans (validationMass_take_le (f.drop start) count) (validationMass_drop_le f start))
  have ho := forms_length_mass (f.take start ++ f.drop (start + count))
  rw [validationMass_append] at ho
  have ht := validationMass_take_le f start
  have hd := validationMass_drop_le f (start + count)
  exact intersectionCounted_le_size _ _ _ _ (by omega)

def quotientPlanningUnitLimit (width budget : Nat) : Nat :=
  2 * budget * intersectionLimit width (3 * budget)

/-- Reserve one intersection charge for each attempted cut in the actual
quotient planner. Formula slicing and construction of the form lists
are separate work. -/
def planQuotientIntersectionsCounted (width : Nat) (f : Formula) (cap : Nat) :
    Option QuotientTree × Nat :=
  let planned := planQuotientCutCounted f cap
  (planned.1, planned.2 * intersectionLimit width (3 * Accounting.mass f))

theorem planQuotientIntersectionsCounted_result (width : Nat) (f : Formula) (cap : Nat) :
    (planQuotientIntersectionsCounted width f cap).1 = planQuotient f cap :=
  planQuotientCutCounted_result f cap

private theorem intersectionLimit_mono {width1 width2 size1 size2 : Nat}
    (hw : width1 ≤ width2) (hs : size1 ≤ size2) :
    intersectionLimit width1 size1 ≤ intersectionLimit width2 size2 := by
  have hel : eliminationCharge width1 width1 ≤ eliminationCharge width2 width2 :=
    Nat.pow_le_pow_left (by omega) 2
  unfold intersectionLimit
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul hs (Nat.mul_le_mul hel (by omega))) hs) _

theorem planQuotientIntersectionsCounted_le (width : Nat) (f : Formula) (cap : Nat)
    (budget : Nat) (hb : Accounting.mass f ≤ budget) :
    (planQuotientIntersectionsCounted width f cap).2 ≤ quotientPlanningUnitLimit width budget := by
  have hrows (rows : Formula) : rows.length ≤ Accounting.mass rows := by
    induction rows with
    | nil => simp [Accounting.mass]
    | cons row rest ih => simp only [Accounting.mass, List.length_cons]; omega
  exact Nat.mul_le_mul
    (Nat.le_trans (planQuotientCutCounted_le f cap) (Nat.mul_le_mul_left _ (Nat.le_trans (hrows f) hb)))
    (intersectionLimit_mono (Nat.le_refl _) (Nat.mul_le_mul_left _ hb))



/-- Cover the cut intersections at each visited planner state by reserving
the work of its quotient planner, even when that state takes another branch. -/
def plannerIntersectionWork (width cap : Nat) (rows : Formula) : Nat :=
  planningWork width cap (fun f => (planQuotientIntersectionsCounted width f cap).2) rows

theorem plannerIntersectionWork_le (width widthLimit cap : Nat) (rows : Formula)
    (budget : Nat) (hw : width ≤ widthLimit) (hb : Accounting.budget rows ≤ budget) :
    plannerIntersectionWork width cap rows ≤
      2 * budget * quotientPlanningUnitLimit widthLimit budget := by
  apply planningWork_le _ _ _ _ _ _ hb
  intro f hf
  have hm := Nat.le_trans (Nat.le_max_right _ _ : Accounting.mass f ≤ Accounting.budget f) hf
  apply Nat.le_trans (planQuotientIntersectionsCounted_le width f cap budget hm)
  exact Nat.mul_le_mul_left _ (intersectionLimit_mono hw (Nat.le_refl _))


end GuardedPooling.Affine
