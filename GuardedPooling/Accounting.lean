import Std

namespace GuardedPooling.Accounting

abbrev Clause (α : Type) := List α
abbrev CNF (α : Type) := List (Clause α)

/-- `sign = value` means that the distinguished literal is satisfied.
    The tail contains all other literals of the clause. -/
abbrev GuardedCNF (α : Type) := List (Bool × Clause α)

def evalCNF (eval : α → Bool) (clauses : CNF α) : Bool :=
  clauses.all (fun clause => clause.any eval)

def evalGuarded (eval : α → Bool) (value : Bool) (clauses : GuardedCNF α) : Bool :=
  clauses.all (fun row => (row.1 == value) || row.2.any eval)

def cofactor (value : Bool) : GuardedCNF α → CNF α
  | [] => []
  | (sign, tail) :: rows =>
      if sign == value then cofactor value rows else tail :: cofactor value rows

theorem cofactor_correct (eval : α → Bool) (value : Bool) (rows : GuardedCNF α) :
    evalCNF eval (cofactor value rows) = evalGuarded eval value rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨sign, tail⟩ := row
    cases value <;> cases sign <;> simp_all [cofactor, evalCNF, evalGuarded]

theorem guard_exists (eval : α → Bool) (rows : GuardedCNF α) :
    (∃ b : Bool, evalGuarded eval b rows = true) ↔
      (evalCNF eval (cofactor false rows) || evalCNF eval (cofactor true rows)) = true := by
  rw [cofactor_correct, cofactor_correct, Bool.or_eq_true]
  constructor
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

def mass : CNF α → Nat
  | [] => 0
  | clause :: clauses => (1 + clause.length) + mass clauses

def guardedMass : GuardedCNF α → Nat
  | [] => 0
  | (_, tail) :: rows => (2 + tail.length) + guardedMass rows

/-- Each row appears in exactly one cofactor and loses one literal. -/
theorem cofactor_mass (rows : GuardedCNF α) :
    mass (cofactor false rows) + mass (cofactor true rows) + rows.length =
      guardedMass rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨sign, tail⟩ := row
    cases sign <;> simp [cofactor, mass, guardedMass] <;> omega

def budget (clauses : CNF α) : Nat := max 1 (mass clauses)

theorem cofactor_budget (row : Bool × Clause α) (rows : GuardedCNF α) :
    budget (cofactor false (row :: rows)) + budget (cofactor true (row :: rows)) ≤
      guardedMass (row :: rows) := by
  have h := cofactor_mass (row :: rows)
  obtain ⟨s, tail⟩ := row
  simp only [budget, List.length_cons, guardedMass] at *
  omega

/-- Full plan semantics with independently certified leaf verdicts.
    The binary product represents a direct sum in the ambient application. -/
inductive Plan where
  | leaf (verdict : Bool) (credit : Nat)
  | product (left right : Plan) (credit : Nat)
  | guard (low high : Plan) (credit : Nat)
  deriving Repr

def Plan.credit : Plan → Nat
  | .leaf _ b => b
  | .product _ _ b => b
  | .guard _ _ b => b

def Plan.nodes : Plan → Nat
  | .leaf _ _ => 1
  | .product l r _ | .guard l r _ => l.nodes + r.nodes + 1

def Plan.evaluate : Plan → Bool
  | .leaf v _ => v
  | .product l r _ => l.evaluate && r.evaluate
  | .guard l r _ => l.evaluate || r.evaluate

def Plan.paid : Plan → Bool
  | .leaf _ b => decide (1 ≤ b)
  | .product l r b | .guard l r b =>
      l.paid && r.paid && decide (l.credit + r.credit ≤ b)

theorem Plan.nodes_le (p : Plan) (h : p.paid = true) : p.nodes + 1 ≤ 2 * p.credit := by
  induction p with
  | leaf v b =>
    simp [Plan.paid] at h
    simp [Plan.nodes, Plan.credit]
    omega
  | product l r b il ir =>
    simp only [Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := il h.1.1
    have hr := ir h.1.2
    have hsum := h.2
    simp only [Plan.nodes, Plan.credit]
    omega
  | guard l r b il ir =>
    simp only [Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at h
    have hl := il h.1.1
    have hr := ir h.1.2
    have hsum := h.2
    simp only [Plan.nodes, Plan.credit]
    omega

/-- The number of candidate pairs at a join of two certified row tables. -/
theorem pair_bound (a b w : Nat) (ha : a ≤ 2 ^ w) (hb : b ≤ 2 ^ w) :
    a * b ≤ 2 ^ (w + w) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

/-- A shared boundary assignment is equivalent to independently feasible
    choices of private witnesses on the two sides. -/
theorem aligned_exists {A B Z : Type} (left : A → Z → Prop) (right : B → Z → Prop) :
    (∃ z a b, left a z ∧ right b z) ↔
      (∃ z, (∃ a, left a z) ∧ ∃ b, right b z) := by
  constructor
  · rintro ⟨z, a, b, ha, hb⟩
    exact ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨z, a, b, ha, hb⟩

def examplePlan : Plan :=
  .product (.guard (.leaf false 2) (.leaf true 2) 4) (.leaf true 1) 5

example : examplePlan.paid = true := by decide
example : examplePlan.evaluate = true := by decide
example : examplePlan.nodes = 5 := by decide

example : cofactor false ([(false, [1]), (true, [2, 3])] : GuardedCNF Nat) = [[2, 3]] := by decide
example : cofactor true ([(false, [1]), (true, [2, 3])] : GuardedCNF Nat) = [[1]] := by decide


end GuardedPooling.Accounting

