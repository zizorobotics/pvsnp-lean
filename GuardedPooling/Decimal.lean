import Std

namespace GuardedPooling.Dimacs

private def validDecimal : Bool → List Char → Bool
  | lastWasDigit, [] => lastWasDigit
  | lastWasDigit, c :: cs =>
    if c = '_' then
      lastWasDigit && validDecimal false cs
    else
      c.isDigit && validDecimal true cs

private theorem validDecimal_eq (s : String.Slice) :
    validDecimal false s.copy.toList = s.isNat := by
  unfold String.Slice.isNat
  simp only [String.Slice.forIn_eq_forIn_toList]
  generalize s.copy.toList = chars
  let visit (c : Char) (state : Option Bool × Bool) : Id (ForInStep (Option Bool × Bool)) :=
    if c = '_' then
      if !state.2 then pure (.done (some false, state.2))
      else pure (.yield (none, false))
    else if c.isDigit then pure (.yield (none, true))
    else pure (.done (some false, state.2))
  let out (state : Option Bool × Bool) : Bool := state.1.getD state.2
  have aux (lastWasDigit : Bool) (cs : List Char) :
      validDecimal lastWasDigit cs = out (Id.run (ForIn.forIn (m := Id) cs (none, lastWasDigit) visit)) := by
    induction cs generalizing lastWasDigit with
    | nil => cases lastWasDigit <;> rfl
    | cons c cs ih =>
      by_cases h : c = '_' <;> cases hd : c.isDigit <;> cases lastWasDigit <;>
        simp [validDecimal, List.forIn_cons, h, hd, visit, pure, bind] <;>
        first | rfl | simpa [visit, pure] using ih false | simpa [visit, pure] using ih true
  exact aux false chars


private def decimalStep (n : Nat) (c : Char) : Nat :=
  if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)

/-- Decimal fold and the number of arithmetic updates. -/
private def foldDecimal (value : Nat) : List Char → Nat × Nat
  | [] => (value, 0)
  | c :: cs =>
    let (result, updates) := foldDecimal (decimalStep value c) cs
    (result, if c = '_' then updates else updates + 1)

private theorem foldDecimal_result (value : Nat) (cs : List Char) :
    (foldDecimal value cs).1 = cs.foldl decimalStep value := by
  induction cs generalizing value with
  | nil => rfl
  | cons c cs ih => exact ih (decimalStep value c)

private theorem foldDecimal_updates (value : Nat) (cs : List Char) :
    (foldDecimal value cs).2 ≤ cs.length := by
  induction cs generalizing value with
  | nil => simp [foldDecimal]
  | cons c cs ih =>
    have h := ih (decimalStep value c)
    simp only [foldDecimal, List.length_cons]
    split <;> omega

private theorem decimalStep_width (n width : Nat) (c : Char)
    (hn : n < 2 ^ width) (hc : c = '_' ∨ c.isDigit = true) :
    decimalStep n c < 2 ^ (width + 4) := by
  rw [Nat.pow_add]
  by_cases h : c = '_'
  · simp only [decimalStep, h, if_true]
    change n < 2 ^ width * 16
    omega
  · have hd := Char.isDigit_iff_toNat.mp (hc.resolve_left h)
    change '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat at hd
    have h0 : '0'.toNat = 48 := rfl
    have h9 : '9'.toNat = 57 := rfl
    simp only [decimalStep, h, if_false, h0]
    change n * 10 + (c.toNat - 48) < 2 ^ width * 16
    rw [h0, h9] at hd
    omega

private theorem validDecimal_chars (s : Bool) (cs : List Char)
    (h : validDecimal s cs = true) : ∀ c ∈ cs, c = '_' ∨ c.isDigit = true := by
  induction cs generalizing s with
  | nil => simp
  | cons x xs ih =>
    intro c hc
    rw [List.mem_cons] at hc
    by_cases hx : x = '_'
    · simp [validDecimal, hx] at h
      rcases hc with rfl | hc
      · exact Or.inl hx
      · exact ih false h.2 _ hc
    · simp [validDecimal, hx] at h
      rcases hc with rfl | hc
      · exact Or.inr h.1
      · exact ih true h.2 _ hc

private theorem foldDecimal_width (value width : Nat) (cs : List Char)
    (hv : value < 2 ^ width) (hc : ∀ c ∈ cs, c = '_' ∨ c.isDigit = true) :
    (foldDecimal value cs).1 < 2 ^ (width + 4 * cs.length) := by
  induction cs generalizing value width with
  | nil => simpa [foldDecimal] using hv
  | cons c cs ih =>
    have hw := ih (decimalStep value c) (width + 4)
      (decimalStep_width value width c hv (hc c (by simp)))
      (fun c h => hc c (List.mem_cons_of_mem _ h))
    simp only [foldDecimal, List.length_cons]
    rwa [show width + 4 * (cs.length + 1) = width + 4 + 4 * cs.length by omega]

/-- The numeric token parser, with a bit-cost RAM charge for validation,
    list traversal and schoolbook arithmetic. The result and charge are
    computed from the same decimal fold. -/
def decimalNatCounted (cs : List Char) : Option Nat × Nat :=
  let check := cs.length + 1
  if validDecimal false cs then
    let folded := foldDecimal 0 cs
    let width := 4 * cs.length + 1
    (some folded.1, 4 * check + (folded.2 + check) * (width + 1)^2)
  else (none, 4 * check)

theorem decimalNatCounted_slice (s : String.Slice) :
    (decimalNatCounted s.copy.toList).1 = s.toNat? := by
  rw [String.Slice.toNat?, String.Slice.foldl_eq_foldl_toList]
  simp only [decimalNatCounted, validDecimal_eq, foldDecimal_result]
  split <;> rfl

theorem decimalNatCounted_width (cs : List Char) (value : Nat)
    (h : (decimalNatCounted cs).1 = some value) : value < 2 ^ (4 * cs.length + 1) := by
  by_cases hv : validDecimal false cs = true
  · simp [decimalNatCounted, hv] at h
    rw [← h]
    simpa [Nat.add_comm] using foldDecimal_width 0 1 cs (by decide)
      (validDecimal_chars false cs hv)
  · simp [decimalNatCounted, hv] at h

theorem decimalNatCounted_cost (cs : List Char) :
    (decimalNatCounted cs).2 ≤ 40 * (cs.length + 1)^3 := by
  simp only [decimalNatCounted]
  split
  · have hu := foldDecimal_updates 0 cs
    have hcount : (foldDecimal 0 cs).2 + (cs.length + 1) ≤ 2 * (cs.length + 1) := by omega
    have hw : 4 * cs.length + 1 + 1 ≤ 4 * (cs.length + 1) := by omega
    have hprod := Nat.mul_le_mul hcount (Nat.pow_le_pow_left hw 2)
    simp only [Nat.mul_pow] at hprod
    have he : 2 * (cs.length + 1) * (4 ^ 2 * (cs.length + 1) ^ 2) =
        32 * (cs.length + 1)^3 := by
      rw [Nat.pow_succ (cs.length + 1) 2]
      change 2 * (cs.length + 1) * (16 * (cs.length + 1) ^ 2) =
        (2 * 16) * ((cs.length + 1) ^ 2 * (cs.length + 1))
      ac_rfl
    rw [he] at hprod
    have hsmall : cs.length + 1 ≤ (cs.length + 1)^3 := by
      conv => lhs; rw [← Nat.pow_one (cs.length + 1)]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  · have hsmall : cs.length + 1 ≤ (cs.length + 1)^3 := by
      conv => lhs; rw [← Nat.pow_one (cs.length + 1)]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    omega

/-- Charge natural header conversion with the same digit fold. -/
def headerCounted (token : String) : Option Nat × Nat :=
  decimalNatCounted token.toList

@[simp] theorem headerCounted_result (token : String) :
    (headerCounted token).1 = token.toNat? := by
  change (decimalNatCounted token.toList).1 = token.toSlice.toNat?
  simpa only [String.copy_toSlice] using decimalNatCounted_slice token.toSlice

theorem headerCounted_cost (token : String) :
    (headerCounted token).2 ≤ 40 * (token.toList.length + 1)^3 :=
  decimalNatCounted_cost token.toList

/-- The sign branch matches the standard signed parser. Its charge includes
    the sign test and a word-sized sign conversion. -/
def signedCounted (token : String) : Option Int × Nat :=
  match token.toSlice.dropPrefix? '-' with
  | none =>
    let counted := headerCounted token
    (counted.1.map Int.ofNat, counted.2 + 4)
  | some rest =>
    let chars := rest.copy.toList
    let counted := decimalNatCounted chars
    (counted.1.map Int.negOfNat, counted.2 + 4 * (chars.length + 1))

@[simp] theorem signedCounted_result (token : String) :
    (signedCounted token).1 = token.toInt? := by
  cases h : token.toSlice.dropPrefix? '-' <;>
    simp only [signedCounted, String.toInt?, String.Slice.toInt?, h, headerCounted_result,
      decimalNatCounted_slice]
  rfl

theorem signedCounted_cost (token : String) :
    (signedCounted token).2 ≤ 44 * (token.toList.length + 1)^3 := by
  have one_le_cube (n : Nat) : n + 1 ≤ (n + 1)^3 := by
    conv => lhs; rw [← Nat.pow_one (n + 1)]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  simp only [signedCounted]
  split
  · have hc := headerCounted_cost token
    have hw := one_le_cube token.toList.length
    omega
  · rename_i rest he
    have hcopy := String.Slice.eq_append_of_dropPrefix?_char_eq_some he
    have hlen : rest.copy.toList.length ≤ token.toList.length := by
      simp only [String.copy_toSlice] at hcopy
      rw [hcopy]
      simp
    have h1 := decimalNatCounted_cost rest.copy.toList
    have h2 := Nat.mul_le_mul_left 40
      (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 3)
    have h3 := one_le_cube token.toList.length
    omega

end GuardedPooling.Dimacs
