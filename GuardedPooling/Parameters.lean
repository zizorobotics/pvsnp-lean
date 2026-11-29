import GuardedPooling.LinearEval

namespace GuardedPooling.Affine

def Row.models (n : Nat) (s : Env) (row : Row) : Prop :=
  dot n s row.vector = row.tag.testBit 0

def Basis.models (n : Nat) (s : Env) (basis : Basis) : Prop := ∀ p ∈ basis, p.2.models n s

theorem row_models_add (n : Nat) (s : Env) (a b : Row)
    (ha : a.models n s) (hb : b.models n s) : (rowXor a b).models n s := by
  simp only [Row.models, rowXor, dot_xor, Nat.testBit_xor] at *
  rw [ha, hb]

private theorem row_models_cancel (n : Nat) (s : Env) (a b : Row)
    (ha : a.models n s) (hb : (rowXor a b).models n s) : b.models n s := by
  have h := row_models_add n s a (rowXor a b) ha hb
  rwa [← rowXor_assoc, rowXor_self, zero_rowXor] at h

theorem reduce_models (n : Nat) (s : Env) (b : Basis) (hb : b.models n s) (r : Row) :
    (reduce b r).models n s ↔ r.models n s := by
  induction b generalizing r with
  | nil => rfl
  | cons p b ih =>
    change (reduce b (if r.vector.testBit p.1 then rowXor r p.2 else r)).models n s ↔ r.models n s
    rw [ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
    split
    · have hp := hb p (by simp)
      constructor
      · intro hr
        rw [rowXor_comm] at hr
        exact row_models_cancel n s p.2 r hp hr
      · exact fun hr => row_models_add n s r p.2 hr hp
    · rfl

private theorem equation_row (n : Nat) (s : Env) (e : Equation) :
    e.asRow.models n s ↔ Satisfies n s e := by
  rcases e with ⟨w, rhs⟩
  cases rhs <;> simp [Equation.asRow, Row.models, Satisfies]

private theorem step_models_ok (n : Nat) (s : Env) (b : Basis) (eq : Equation)
    (hgood : ¬ ((insert b eq.asRow).2.vector == 0 && (insert b eq.asRow).2.tag.testBit 0) = true) :
    (insert b eq.asRow).1.models n s ↔ b.models n s ∧ Satisfies n s eq := by
  rw [← equation_row]
  constructor
  · intro h
    let r := reduce b eq.asRow
    have hb : b.models n s := by
      intro p hp
      apply h p
      by_cases hz : r.vector = 0
      · simpa [insert, r, hz] using hp
      · simp [insert, r, hz, mem_placePivot, hp]
    refine ⟨hb, (reduce_models n s b hb eq.asRow).mp ?_⟩
    by_cases hz : r.vector = 0
    · have ht : r.tag.testBit 0 = false := by
        cases he : r.tag.testBit 0
        · rfl
        · exact False.elim (hgood (by simp [insert, r, hz, he]))
      change dot n s r.vector = r.tag.testBit 0
      rw [hz, ht, dot_zero]
    · have hi := h (r.vector.log2, r) (by simp [insert, r, hz, mem_placePivot])
      exact hi
  · rintro ⟨hb, he⟩
    exact (insert_closed b eq.asRow (Row.models n s) (row_models_add n s) hb he).1

private theorem step_models_fail (n : Nat) (s : Env) (b : Basis) (eq : Equation)
    (hbad : ((insert b eq.asRow).2.vector == 0 && (insert b eq.asRow).2.tag.testBit 0) = true) :
    ¬ (b.models n s ∧ Satisfies n s eq) := by
  rintro ⟨hb, he⟩
  let r := reduce b eq.asRow
  have h : (insert b eq.asRow).2 = r := by simp [insert, r]; split <;> rfl
  rw [h] at hbad
  simp only [Bool.and_eq_true, beq_iff_eq] at hbad
  have hh := (reduce_models n s b hb eq.asRow).mpr ((equation_row n s eq).mpr he)
  change r.models n s at hh
  simp [Row.models, hbad.1, hbad.2, dot_zero] at hh

theorem equationBasis_spec (n : Nat) (s : Env) (b : Basis) (eqs : List Equation) :
    (match equationBasis b eqs with
     | none => False
     | some b => b.models n s) ↔ b.models n s ∧ ∀ e ∈ eqs, Satisfies n s e := by
  induction eqs generalizing b with
  | nil => simp [equationBasis]
  | cons eq rest ih =>
    by_cases h : ((insert b eq.asRow).2.vector == 0 && (insert b eq.asRow).2.tag.testBit 0) = true
    · simp only [equationBasis, h, if_true, List.mem_cons, forall_eq_or_imp, false_iff]
      exact fun ⟨hb, hq, _⟩ => step_models_fail n s b eq h ⟨hb, hq⟩
    · change (match (if ((insert b eq.asRow).2.vector == 0 &&
          (insert b eq.asRow).2.tag.testBit 0) = true then none
          else equationBasis (insert b eq.asRow).1 rest) with
        | none => False
        | some out => out.models n s) ↔ _
      rw [if_neg h, ih, step_models_ok n s b eq h]
      simp [and_assoc]

theorem equationBasis_echelon (b : Basis) (eqs : List Equation) (out : Basis)
    (he : Echelon b) (h : equationBasis b eqs = some out) : Echelon out := by
  induction eqs generalizing b with
  | nil => have h' : b = out := Option.some.inj h; exact h' ▸ he
  | cons eq eqs ih =>
    change (if ((insert b eq.asRow).2.vector == 0 &&
      (insert b eq.asRow).2.tag.testBit 0) = true then none
      else equationBasis (insert b eq.asRow).1 eqs) = some out at h
    by_cases hc : ((insert b eq.asRow).2.vector == 0 && (insert b eq.asRow).2.tag.testBit 0) = true
    · rw [if_pos hc] at h
      cases h
    · rw [if_neg hc] at h
      exact ih _ (he.insert eq.asRow) h

theorem equationBasis_width (b : Basis) (eqs : List Equation) (out : Basis) (n : Nat)
    (hb : ∀ p ∈ b, p.2.vector < 2 ^ n) (he : ∀ e ∈ eqs, e.1 < 2 ^ n)
    (h : equationBasis b eqs = some out) : ∀ p ∈ out, p.2.vector < 2 ^ n := by
  induction eqs generalizing b with
  | nil =>
    have h' : b = out := Option.some.inj h
    exact h' ▸ hb
  | cons eq rest ih =>
    change (if ((insert b eq.asRow).2.vector == 0 &&
      (insert b eq.asRow).2.tag.testBit 0) = true then none
      else equationBasis (insert b eq.asRow).1 rest) = some out at h
    by_cases hc : ((insert b eq.asRow).2.vector == 0 && (insert b eq.asRow).2.tag.testBit 0) = true
    · rw [if_pos hc] at h
      cases h
    · have hs := (insert_closed b eq.asRow (fun r => r.vector < 2 ^ n)
        (fun _ _ ha hb => Nat.xor_lt_two_pow ha hb) hb (he eq (by simp))).1
      rw [if_neg hc] at h
      exact ih _ hs (fun e hm => he e (List.mem_cons_of_mem _ hm)) h

def Basis.assign (basis : Basis) (n : Nat) (t : Env) : Env :=
  fun i => let f := coordinateForm basis i; xor (dot n t f.1) f.2

private def readReduced (basis : Basis) (n : Nat) (t : Env) (w : Word) : Bool :=
  let r := reduce basis ⟨w, 0⟩
  xor (dot n t r.vector) (r.tag.testBit 0)

private theorem readReduced_add (basis : Basis) (n : Nat) (t : Env) (a b : Word) :
    readReduced basis n t (a ^^^ b) = xor (readReduced basis n t a) (readReduced basis n t b) := by
  have h : (⟨a ^^^ b, 0⟩ : Row) = rowXor ⟨a, 0⟩ ⟨b, 0⟩ := by simp [rowXor]
  unfold readReduced
  rw [h, reduce_linear]
  simp only [rowXor, dot_xor, Nat.testBit_xor]
  cases dot n t (reduce basis ⟨a, 0⟩).vector <;> cases dot n t (reduce basis ⟨b, 0⟩).vector <;>
    cases (reduce basis ⟨a, 0⟩).tag.testBit 0 <;> cases (reduce basis ⟨b, 0⟩).tag.testBit 0 <;> rfl

theorem Basis.assign_models (b : Basis) (n : Nat) (t : Env) (he : Echelon b)
    (hw : ∀ p ∈ b, p.2.vector < 2 ^ n) : b.models n (b.assign n t) := by
  intro p hp
  have h0 : readReduced b n t 0 = false := by simp [readReduced, dot_zero]
  have heval := linear_eval (readReduced b n t) h0 (readReduced_add b n t) n p.2.vector (hw p hp)
  change dot n (b.assign n t) p.2.vector = p.2.tag.testBit 0
  change _ = dot n (b.assign n t) p.2.vector at heval
  rw [← heval]
  have hsplit : (⟨p.2.vector, 0⟩ : Row) = rowXor p.2 ⟨0, p.2.tag⟩ := by
    ext <;> simp [rowXor]
  simp [readReduced, hsplit, reduce_linear, reduce_basis_row b he hp, dot_zero]

theorem Basis.assign_fixes (b : Basis) (n : Nat) (s : Env) (hm : b.models n s) :
    ∀ i < n, b.assign n s i = s i := by
  intro i hi
  have h (p : Nat × Row) (hp : p ∈ b) :
      dot n s p.2.vector = dot 1 (fun _ => true) p.2.tag := by
    simpa [dot, Row.models] using hm p hp
  have hh := reduce_preserves_tag b ⟨coordinate i, 0⟩ n 1 s (fun _ => true) h
  simpa [Basis.assign, coordinateForm, discrepancy, dot_coordinate, hi, dot] using hh

def evalFormArray (fs : Array Form) (n : Nat) (t : Env) : Env :=
  fun i => match fs[i]? with
    | none => false
    | some (w, off) => xor (dot n t w) off

theorem dot_congr_env (n : Nat) (a t : Env) (agree : ∀ i < n, a i = t i) (w : Word) :
    dot n a w = dot n t w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot]
    rw [agree n (by omega), ih (fun i hi => agree i (by omega))]

theorem parameterize_some_exact (n : Nat) (eqs : List Equation) (fs : Array Form)
    (h : parameterize n eqs = some fs) (hbits : ∀ e ∈ eqs, e.1 < 2 ^ n) :
    (∀ t : Env, ∀ e ∈ eqs, Satisfies n (evalFormArray fs n t) e) ∧
      (∀ s : Env, (∀ e ∈ eqs, Satisfies n s e) → ∀ i < n, evalFormArray fs n s i = s i) := by
  cases he : equationBasis [] eqs with
  | none => simp [parameterize, he] at h
  | some b =>
    have hf : ((List.range n).map (coordinateForm b)).toArray = fs := by
      simpa [parameterize, he] using h
    subst fs
    have each : ∀ t i, i < n → evalFormArray ((List.range n).map (coordinateForm b)).toArray n t i =
        b.assign n t i := by
      intro t i hi
      simp [evalFormArray, Basis.assign, hi]
    have hemi := equationBasis_echelon [] eqs b (by simp [Echelon]) he
    have hwidth := equationBasis_width [] eqs b n (by simp) hbits he
    have hbmp (s : Env) : b.models n s ↔ ∀ e ∈ eqs, Satisfies n s e := by
      simpa [he, Basis.models] using equationBasis_spec n s [] eqs
    constructor
    · intro t e hem
      have hm := ((hbmp (b.assign n t)).mp (b.assign_models n t hemi hwidth)) e hem
      unfold Satisfies at *
      rwa [dot_congr_env n _ _ (each t) e.1]
    · intro s hs i hi
      exact (each s i hi).trans (b.assign_fixes n s ((hbmp s).mpr hs) i hi)

theorem parameterize_none_unsat (n : Nat) (eqs : List Equation)
    (h : parameterize n eqs = none) :
    ¬ ∃ s : Env, ∀ e ∈ eqs, Satisfies n s e := by
  rintro ⟨s, hs⟩
  cases he : equationBasis [] eqs with
  | none =>
    have hh := (equationBasis_spec n s [] eqs).mpr ⟨by simp [Basis.models], hs⟩
    simp [he] at hh
  | some b => simp [parameterize, he] at h

theorem equationBasis_consistent (n : Nat) (eqs : List Equation)
    (hbits : ∀ e ∈ eqs, e.1 < 2 ^ n) :
    (equationBasis [] eqs).isSome = true ↔ ∃ s : Env, ∀ e ∈ eqs, Satisfies n s e := by
  cases he : equationBasis [] eqs with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact parameterize_none_unsat n eqs (by simp [parameterize, he])
  | some b =>
    simp only [Option.isSome_some, true_iff]
    let fs := ((List.range n).map (coordinateForm b)).toArray
    have hp : parameterize n eqs = some fs := by simp [parameterize, he, fs]
    exact ⟨evalFormArray fs n (fun _ => false), (parameterize_some_exact n eqs fs hp hbits).1 _⟩

end GuardedPooling.Affine
