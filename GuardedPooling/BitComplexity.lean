import GuardedPooling.Solver

/-! Bounds for the plan ledger and the finite quotient table scans.
These are components of a bit-complexity proof. The reduction from DIMACS
operations and machine arithmetic to this accounting still needs a proof. -/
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

This source-level argument describes the scope of the remaining Lean
refinement. In particular the individual phase envelopes have not been
linked to a formal bit-cost evaluator of the executable.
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

end GuardedPooling.Affine
