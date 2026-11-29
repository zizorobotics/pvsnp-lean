import GuardedPooling.CNF
import GuardedPooling.Decimal

namespace GuardedPooling.Dimacs

def literal (value : Int) : Lit := (value.natAbs - 1, decide (0 < value))

/-- A token stream represents an ordered list of zero-terminated clauses.
    The unfinished prefix excludes the terminator and is stored in order. -/
inductive Decodes (numVars : Nat) : List Int → List Int → CNF → Prop where
  | done : Decodes numVars [] [] []
  | zero {pending rest rows} :
      Decodes numVars [] rest rows →
        Decodes numVars pending (0 :: rest) (pending.map literal :: rows)
  | literal {pending rest rows x} :
      x ≠ 0 → x.natAbs ≤ numVars →
      Decodes numVars (pending ++ [x]) rest rows →
        Decodes numVars pending (x :: rest) rows

private def tokenChars (cs : List Char) : List (List Char) :=
  (((cs.filter (· != '\r')).splitOnP fun c => c == ' ' || c == '\t')).filter
    (fun word => !word.isEmpty)

def tokens (line : String) : List String :=
  (tokenChars line.toList).map String.ofList

def lines (input : String) : List (List String) :=
  (((input.toList.splitOn '\n').map tokenChars).map fun row => row.map String.ofList).filter
    (fun xs => !xs.isEmpty && xs.head? != some "c")

private theorem split_flatten_length_le {α : Type} (sep : α → Bool) (xs : List α) :
    (xs.splitOnP sep).flatten.length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.splitOnP_cons_eq_if_modifyHead]
    by_cases h : sep x = true
    · simpa [h] using Nat.le_trans ih (Nat.le_succ _)
    · have hn := List.splitOnP_ne_nil sep xs
      cases he : xs.splitOnP sep with
      | nil => exact (hn he).elim
      | cons first rest =>
        simp only [he, List.flatten_cons, List.length_append] at ih
        have hf : sep x = false := by simpa using h
        simp only [hf, Bool.false_eq_true, if_false, List.modifyHead,
          List.flatten_cons, List.length_append, List.length_cons]
        omega

private theorem nonemptyTokens_le {α : Type} (xs : List (List α)) :
    (xs.filter fun x => !x.isEmpty).length ≤ xs.flatten.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, List.isEmpty_cons,
      Bool.not_false, ite_true, Bool.false_eq_true, if_false, List.flatten_cons,
      List.nil_append, List.length_cons, List.length_append]
    · exact ih
    · omega

private theorem tokenChars_le (cs : List Char) : (tokenChars cs).length ≤ cs.length := by
  unfold tokenChars
  exact Nat.le_trans (nonemptyTokens_le _)
    (Nat.le_trans (split_flatten_length_le _ _) (List.length_filter_le ..))

theorem lines_token_count (input : String) : (lines input).flatten.length ≤ input.toList.length := by
  let kept := ((input.toList.splitOn '\n').map tokenChars).map fun row => row.map String.ofList
  have hs (xs : List (List Char)) :
      ((xs.map tokenChars).map fun row => row.map String.ofList).flatten.length ≤ xs.flatten.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_map]
      exact Nat.add_le_add (tokenChars_le x) ih
  have filterFlatten (xs : List (List String)) (keep : List String → Bool) :
      (xs.filter keep).flatten.length ≤ xs.flatten.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases h : keep x <;> simp only [List.filter_cons, h, Bool.false_eq_true, if_false, if_true,
        List.flatten_cons, List.length_append] <;> omega
  have ht : (lines input).flatten.length ≤ kept.flatten.length :=
    filterFlatten kept _
  exact Nat.le_trans ht (Nat.le_trans (hs _)
    (by simpa [List.splitOn_eq_splitOnP] using split_flatten_length_le (· == '\n') input.toList))

theorem chars_le_utf8Bytes (input : String) : input.toList.length ≤ input.utf8ByteSize := by
  have aux (cs : List Char) :
      cs.length ≤ (cs.flatMap String.utf8EncodeChar).length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, String.length_utf8EncodeChar]
      have hp := Char.utf8Size_pos c
      omega
  have he : input.toList.utf8Encode = input.toByteArray := by simp [← String.toByteArray_ofList]
  rw [String.utf8ByteSize, ← he]
  simpa [List.utf8Encode] using aux input.toList

def readInt (token : String) : Except String Int :=
  match token.toInt? with
  | none => .error s!"Invalid literal: {token}"
  | some value => .ok value

def readTokens (numVars : Nat) (pending : List Int) :
    List String → Except String CNF
  | [] =>
    if pending.isEmpty then .ok [] else .error "Last DIMACS clause is missing its zero terminator"
  | token :: rest => do
    let value ← readInt token
    if value = 0 then
      let rows ← readTokens numVars [] rest
      pure (pending.reverse.map literal :: rows)
    else if value.natAbs > numVars then .error s!"Literal outside header range: {token}"
    else readTokens numVars (value :: pending) rest

private def readTokensLoop (numVars : Nat) (pending : List Int) (reversed : CNF) :
    List String → Except String CNF
  | [] =>
    if pending.isEmpty then .ok reversed.reverse
    else .error "Last DIMACS clause is missing its zero terminator"
  | token :: rest => do
    let value ← readInt token
    if value = 0 then
      readTokensLoop numVars [] (pending.reverse.map literal :: reversed) rest
    else if value.natAbs > numVars then .error s!"Literal outside header range: {token}"
    else readTokensLoop numVars (value :: pending) reversed rest

private theorem readTokensLoop_exact (n : Nat) (pending : List Int) (rev : CNF)
    (ts : List String) :
    readTokensLoop n pending rev ts = (readTokens n pending ts).map (rev.reverse ++ ·) := by
  induction ts generalizing pending rev with
  | nil => cases pending <;> simp [readTokensLoop, readTokens, Except.map]
  | cons tok ts ih =>
    cases hr : readInt tok with
    | error msg => simp [readTokensLoop, readTokens, hr, Except.bind, bind, Except.map]
    | ok x =>
      by_cases hx : x = 0
      · subst x
        have hi := ih [] (pending.reverse.map literal :: rev)
        simp only [readTokensLoop, readTokens, hr, bind, Except.bind]
        rw [hi]
        cases readTokens n [] ts <;> simp [Except.map, pure, Except.pure, List.append_assoc]
      · by_cases hw : x.natAbs > n
        · simp [readTokensLoop, readTokens, hr, hx, hw, bind, Except.bind, Except.map]
        · simp only [readTokensLoop, readTokens, hr, bind, Except.bind, if_neg hx, if_neg hw]
          exact ih _ _

private def readBody (n : Nat) (ts : List String) : Except String CNF :=
  readTokensLoop n [] [] ts

private theorem readBody_eq (n : Nat) (ts : List String) : readBody n ts = readTokens n [] ts := by
  unfold readBody
  rw [readTokensLoop_exact]
  cases readTokens n [] ts <;> rfl

/-- Counts token visits, including visits that fail to decode. The charge
    for decimal conversion itself depends on the token's bit length. -/
def tokenVisits (n : Nat) : List String → Nat
  | [] => 0
  | token :: rest =>
    match readInt token with
    | .error _ => 1
    | .ok value =>
      if value ≠ 0 ∧ value.natAbs > n then 1 else 1 + tokenVisits n rest

theorem tokenVisits_le (n : Nat) (ts : List String) : tokenVisits n ts ≤ ts.length := by
  induction ts with
  | nil => simp [tokenVisits]
  | cons t ts ih =>
    simp only [tokenVisits, List.length_cons]
    split
    · omega
    · split <;> omega

theorem tokenVisits_complete (n : Nat) (pending : List Int) (ts : List String) (f : CNF)
    (h : readTokens n pending ts = .ok f) : tokenVisits n ts = ts.length := by
  induction ts generalizing pending f with
  | nil => rfl
  | cons t ts ih =>
    cases ht : readInt t with
    | error msg =>
      simp only [readTokens, ht, bind, Except.bind] at h
      cases h
    | ok v =>
      by_cases hz : v = 0
      · subst v
        cases hr : readTokens n [] ts with
        | error e =>
          simp only [readTokens, ht, hr, bind, Except.bind] at h
          cases h
        | ok body => simp [tokenVisits, ht, ih _ _ hr, Nat.add_comm]
      · by_cases hb : v.natAbs > n
        · simp only [readTokens, ht, bind, Except.bind, if_neg hz, if_pos hb] at h
          cases h
        · have hr : readTokens n (v :: pending) ts = .ok f := by
            simpa only [readTokens, ht, bind, Except.bind, if_neg hz, if_neg hb] using h
          simp [tokenVisits, ht, hz, hb, ih _ _ hr, Nat.add_comm]

def Parses (input : String) (f : CNF) : Prop :=
  ∃ numVars count varToken countToken body values,
    lines input = ["p", "cnf", varToken, countToken] :: body ∧
    varToken.toNat? = some numVars ∧ countToken.toNat? = some count ∧
    body.flatten.mapM readInt = .ok values ∧ Decodes numVars [] values f ∧ f.length = count

def parseDimacs (input : String) : Except String CNF := do
  match lines input with
  | ["p", "cnf", v, m] :: body =>
    let some numVars := v.toNat? | throw "Invalid DIMACS variable count"
    let some numClauses := m.toNat? | throw "Invalid DIMACS clause count"
    let f ← readBody numVars body.flatten
    if f.length = numClauses then return f else throw "DIMACS clause count does not match header"
  | _ => throw "Expected a p cnf header"

theorem readTokens_sound (n : Nat) (pending : List Int) (ts : List String) (f : CNF)
    (h : readTokens n pending ts = .ok f) :
    ∃ values, ts.mapM readInt = .ok values ∧ Decodes n pending.reverse values f := by
  induction ts generalizing pending f with
  | nil =>
    cases pending with
    | nil =>
      have hf : [] = f := Except.ok.inj h
      subst f
      exact ⟨[], rfl, .done⟩
    | cons x xs => cases h
  | cons tok ts ih =>
    cases hv : readInt tok with
    | error msg =>
      simp only [readTokens, hv] at h
      cases h
    | ok v =>
      by_cases hz : v = 0
      · subst v
        cases hr : readTokens n [] ts with
        | error msg =>
          simp only [readTokens, hv, hr] at h
          cases h
        | ok f' =>
          simp only [readTokens, hv, hr] at h
          have he : pending.reverse.map literal :: f' = f := Except.ok.inj h
          subst f
          obtain ⟨values, hvs, hd⟩ := ih [] f' hr
          exact ⟨0 :: values, by rw [List.mapM_cons, hv, hvs]; rfl, .zero hd⟩
      · by_cases hb : v.natAbs > n
        · simp only [readTokens, hv, Except.bind, bind, if_neg hz, if_pos hb] at h
          cases h
        · have hd' : readTokens n (v :: pending) ts = .ok f := by
            simpa only [readTokens, hv, if_neg hz, if_neg hb, Except.bind, bind] using h
          obtain ⟨values, hvs, hd⟩ := ih _ _ hd'
          exact ⟨v :: values, by rw [List.mapM_cons, hv, hvs]; rfl,
            .literal hz (Nat.le_of_not_gt hb) (by simpa using hd)⟩

theorem parseDimacs_sound (input : String) (f : CNF) (hp : parseDimacs input = .ok f) :
    Parses input f := by
  unfold parseDimacs at hp
  simp only [readBody_eq] at hp
  split at hp
  · rename_i v m body hlines
    cases hv : v.toNat? with
    | none => simp [hv] at hp
    | some n =>
      cases hm : m.toNat? with
      | none => simp [hv, hm] at hp
      | some count =>
        cases hf : readTokens n [] body.flatten with
        | error msg => simp [hv, hm, hf, bind, Except.bind] at hp
        | ok rows =>
          by_cases he : rows.length = count
          · simp [hv, hm, hf, he, bind, Except.bind] at hp
            have hrs : rows = f := Except.ok.inj hp
            subst f
            obtain ⟨vs, hvs, hd⟩ := readTokens_sound _ _ _ _ hf
            exact ⟨n, count, v, m, body, vs, hlines, hv, hm, hvs, hd, he⟩
          · simp [hv, hm, hf, he, bind, Except.bind] at hp
  · cases hp

theorem readTokens_complete (n : Nat) (pending values : List Int) (tokens : List String)
    (f : CNF) (hread : tokens.mapM readInt = .ok values) (h : Decodes n pending values f) :
    readTokens n pending.reverse tokens = .ok f := by
  induction h generalizing tokens with
  | done =>
    cases tokens with
    | nil => rfl
    | cons tok ts =>
      rw [List.mapM_cons] at hread
      cases ht : readInt tok with
      | error e => rw [ht] at hread; cases hread
      | ok x =>
        cases hs : ts.mapM readInt <;> rw [ht, hs] at hread <;> cases hread
  | @zero pending rest rows hd ih =>
    cases tokens with
    | nil => cases hread
    | cons tok ts =>
      rw [List.mapM_cons] at hread
      cases ht : readInt tok with
      | error e => rw [ht] at hread; cases hread
      | ok x =>
        cases hs : ts.mapM readInt with
        | error e => rw [ht, hs] at hread; cases hread
        | ok xs =>
          rw [ht, hs] at hread
          have he : x :: xs = 0 :: rest := Except.ok.inj hread
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          have hr : readTokens n [] ts = .ok rows := ih ts hs
          simp [readTokens, ht, hr, Except.bind, bind, pure, Except.pure]
  | @literal pending rest rows x hx hb hd ih =>
    cases tokens with
    | nil => cases hread
    | cons tok ts =>
      rw [List.mapM_cons] at hread
      cases ht : readInt tok with
      | error e => rw [ht] at hread; cases hread
      | ok y =>
        cases hs : ts.mapM readInt with
        | error e => rw [ht, hs] at hread; cases hread
        | ok xs =>
          rw [ht, hs] at hread
          have he : y :: xs = x :: rest := Except.ok.inj hread
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          have hr := ih ts hs
          simpa [readTokens, ht, hx, Nat.not_lt_of_ge hb, Except.bind, bind] using hr

theorem parseDimacs_exact (input : String) (f : CNF) :
    parseDimacs input = .ok f ↔ Parses input f := by
  constructor
  · exact parseDimacs_sound input f
  · rintro ⟨n, count, v, m, body, values, hl, hv, hm, hread, hd, hcount⟩
    have hr : readTokens n [] body.flatten = .ok f :=
      readTokens_complete n [] values body.flatten f hread hd
    simp [parseDimacs, hl, hv, hm, readBody_eq, hr, hcount, Except.bind, bind, pure, Except.pure]

/-- Counts literal and terminator tokens in the parsed formula. -/
def tokenMass (f : CNF) : Nat := (f.map (fun row => row.length + 1)).sum

theorem Decodes.tokenMass {n : Nat} {pending values : List Int} {f : CNF}
    (h : Decodes n pending values f) : tokenMass f = pending.length + values.length := by
  induction h with
  | done => rfl
  | @zero pending rest rows h ih =>
    simp only [Dimacs.tokenMass, List.map_cons, List.sum_cons, List.length_map,
      List.length_cons, List.length_nil] at *
    omega
  | literal _ _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem parseDimacs_tokenMass (input : String) (f : CNF) (h : parseDimacs input = .ok f) :
    ∃ body v m, lines input = ["p", "cnf", v, m] :: body ∧ tokenMass f = body.flatten.length := by
  obtain ⟨n, count, v, m, body, values, hlines, _, _, hint, hd, _⟩ := parseDimacs_sound input f h
  have sameLength (ts : List String) (xs : List Int)
      (h : ts.mapM readInt = .ok xs) : xs.length = ts.length := by
    induction ts generalizing xs with
    | nil =>
      have he : [] = xs := Except.ok.inj h
      simp [← he]
    | cons t ts ih =>
      rw [List.mapM_cons] at h
      cases ht : readInt t with
      | error err => rw [ht] at h; cases h
      | ok x =>
        cases hs : ts.mapM readInt with
        | error err => rw [ht, hs] at h; cases h
        | ok rest =>
          rw [ht, hs] at h
          have he : x :: rest = xs := Except.ok.inj h
          simp [← he, ih _ hs]
  exact ⟨body, v, m, hlines, by simpa [sameLength _ _ hint] using hd.tokenMass⟩

theorem tokenMass_le_bytes (input : String) (f : CNF) (h : parseDimacs input = .ok f) :
    tokenMass f ≤ input.utf8ByteSize := by
  obtain ⟨body, v, m, hl, hm⟩ := parseDimacs_tokenMass input f h
  have ht := lines_token_count input
  rw [hl] at ht
  simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at ht
  exact Nat.le_trans (by omega) (chars_le_utf8Bytes input)

theorem length_le_tokenMass (f : CNF) : f.length ≤ tokenMass f := by
  induction f with
  | nil => simp [tokenMass]
  | cons r rs ih =>
    simp only [tokenMass, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega



/-- Character mass, as opposed to the number of tokens. This pays for
    decimal digits even when a malformed token contains many characters. -/
theorem lines_char_count (input : String) :
    ((lines input).flatten.flatMap String.toList).length ≤ input.toList.length := by
  have filterMass {α β : Type} (xs : List α) (keep : α → Bool) (expand : α → List β) :
      ((xs.filter keep).flatMap expand).length ≤ (xs.flatMap expand).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases h : keep x <;> simp only [List.filter_cons, h, Bool.false_eq_true, if_true, if_false,
        List.flatMap_cons, List.length_append] <;> omega
  have rowMass (cs : List Char) :
      ((tokenChars cs).flatten).length ≤ cs.length := by
    unfold tokenChars
    have h := filterMass ((cs.filter (· != '\r')).splitOnP fun c => c == ' ' || c == '\t')
      (fun word => !word.isEmpty) id
    rw [← List.flatten_eq_flatMap, ← List.flatten_eq_flatMap] at h
    exact Nat.le_trans h (Nat.le_trans (split_flatten_length_le _ _) (List.length_filter_le ..))
  have encodeRow (cs : List (List Char)) :
      ((cs.map String.ofList).flatMap String.toList) = cs.flatten := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [ih]
  have allRows (xs : List (List Char)) :
      ((((xs.map tokenChars).map fun row => row.map String.ofList).flatten).flatMap
        String.toList).length ≤ xs.flatten.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.length_append, encodeRow]
      exact Nat.add_le_add (rowMass x) ih
  unfold lines
  simp only [List.flatten_eq_flatMap, List.flatMap_assoc] at *
  apply Nat.le_trans (filterMass _ _ (fun row : List String => row.flatMap String.toList))
  exact Nat.le_trans (allRows _)
    (by simpa only [List.splitOn_eq_splitOnP, List.flatten_eq_flatMap] using
      split_flatten_length_le (· == '\n') input.toList)

private def readIntCounted (token : String) : Except String Int × Nat :=
  let parsed := signedCounted token
  ((match parsed.1 with
    | none => .error s!"Invalid literal: {token}"
    | some value => .ok value), parsed.2)

private theorem readIntCounted_result (token : String) :
    (readIntCounted token).1 = readInt token := by
  simp [readIntCounted, readInt]

private def readTokensDecimalCounted (numVars : Nat) (pending : List Int) (reversed : CNF) :
    List String → Except String CNF × Nat
  | [] => (if pending.isEmpty then .ok reversed.reverse
    else .error "Last DIMACS clause is missing its zero terminator", 0)
  | token :: rest =>
    let parsed := readIntCounted token
    match parsed.1 with
    | .error msg => (.error msg, parsed.2)
    | .ok value =>
      if value = 0 then
        let body := readTokensDecimalCounted numVars [] (pending.reverse.map literal :: reversed) rest
        (body.1, parsed.2 + body.2)
      else if value.natAbs > numVars then
        (.error s!"Literal outside header range: {token}", parsed.2)
      else
        let body := readTokensDecimalCounted numVars (value :: pending) reversed rest
        (body.1, parsed.2 + body.2)

private theorem readTokensDecimalCounted_result (numVars : Nat) (pending : List Int)
    (reversed : CNF) (tokens : List String) :
    (readTokensDecimalCounted numVars pending reversed tokens).1 =
      readTokensLoop numVars pending reversed tokens := by
  induction tokens generalizing pending reversed with
  | nil => rfl
  | cons t ts ih =>
    cases h : readInt t with
    | error msg =>
      simp only [readTokensDecimalCounted, readIntCounted_result, readTokensLoop, h,
        bind, Except.bind]
    | ok value =>
      by_cases hzero : value = 0
      · simp [readTokensDecimalCounted, readIntCounted_result, readTokensLoop, h, hzero,
          ih, bind, Except.bind]
      · by_cases hw : numVars < value.natAbs <;>
          simp [readTokensDecimalCounted, readIntCounted_result, readTokensLoop, h, hzero, hw,
            ih, bind, Except.bind]

/-- Count the decimal conversion bit charges along the same branches as
    the DIMACS parser, including the token responsible for a rejection.
    Lexer, CNF construction and comparisons outside the decimal fold
    are accounted separately. -/
def parseDimacsDecimalCounted (input : String) : Except String CNF × Nat :=
  match lines input with
  | ["p", "cnf", v, m] :: body =>
    let vars := headerCounted v
    match vars.1 with
    | none => (.error "Invalid DIMACS variable count", vars.2)
    | some numVars =>
      let count := headerCounted m
      match count.1 with
      | none => (.error "Invalid DIMACS clause count", vars.2 + count.2)
      | some numClauses =>
        let parsed := readTokensDecimalCounted numVars [] [] body.flatten
        let result := parsed.1.bind fun f =>
          if f.length = numClauses then .ok f
          else .error "DIMACS clause count does not match header"
        (result, vars.2 + count.2 + parsed.2)
  | _ => (.error "Expected a p cnf header", 0)

theorem parseDimacsDecimalCounted_result (input : String) :
    (parseDimacsDecimalCounted input).1 = parseDimacs input := by
  unfold parseDimacsDecimalCounted parseDimacs
  split
  · rename_i v m body hlines
    cases hv : v.toNat? with
    | none => simp [hv] <;> rfl
    | some numVars =>
      cases hm : m.toNat? <;>
        simp [hv, hm, readTokensDecimalCounted_result, readBody, bind, Except.bind,
          pure, Except.pure, throw] <;> rfl
  · rfl

private def charBudget (ts : List String) : Nat :=
  (ts.flatMap String.toList).length + ts.length

private theorem readTokensDecimalCounted_cost (numVars : Nat) (pending : List Int)
    (reversed : CNF) (tokens : List String) (width : Nat) (hw : charBudget tokens ≤ width) :
    (readTokensDecimalCounted numVars pending reversed tokens).2 ≤
      44 * width^2 * charBudget tokens := by
  induction tokens generalizing pending reversed with
  | nil => simp [readTokensDecimalCounted, charBudget]
  | cons t ts ih =>
    have he : charBudget (t :: ts) = (t.toList.length + 1) + charBudget ts := by
      simp only [charBudget, List.flatMap_cons, List.length_append, List.length_cons]
      omega
    have ht : t.toList.length + 1 ≤ width := by omega
    have hs : charBudget ts ≤ width := by omega
    have hc := signedCounted_cost t
    have hh : (readIntCounted t).2 ≤ 44 * width^2 * (t.toList.length + 1) := by
      simp only [readIntCounted]
      apply Nat.le_trans hc
      rw [Nat.pow_succ (t.toList.length + 1) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
    simp only [readTokensDecimalCounted]
    rw [he, Nat.mul_add]
    split
    · omega
    · rename_i value hvalue
      split
      · have hrest := ih [] (pending.reverse.map literal :: reversed) hs
        omega
      · split
        · omega
        · rename_i hwidth
          have hrest := ih (value :: pending) reversed hs
          omega

/-- The numeric conversion bit charge is cubic in the original UTF-8
    byte size, uniformly over accepted and rejected inputs. -/
theorem parseDimacsDecimalCounted_cost (input : String) :
    (parseDimacsDecimalCounted input).2 ≤ 352 * (input.utf8ByteSize + 1)^3 := by
  have hc := Nat.le_trans (lines_char_count input) (chars_le_utf8Bytes input)
  have ht := Nat.le_trans (lines_token_count input) (chars_le_utf8Bytes input)
  let width := 2 * (input.utf8ByteSize + 1)
  have hw : charBudget (lines input).flatten ≤ width := by
    unfold charBudget width
    omega
  have total : 44 * width^2 * width = 352 * (input.utf8ByteSize + 1)^3 := by
    rw [Nat.mul_assoc, ← Nat.pow_succ, show width = 2 * (input.utf8ByteSize + 1) from rfl,
      Nat.mul_pow, ← Nat.mul_assoc]
  rw [← total]
  unfold parseDimacsDecimalCounted
  split
  · rename_i v m body hlines
    have hmass : v.toList.length + 1 + (m.toList.length + 1) +
        charBudget body.flatten ≤ width := by
      rw [hlines] at hw
      simp only [charBudget, List.flatten_cons, List.cons_append, List.nil_append, List.flatMap_cons,
        List.length_append, List.length_cons] at hw ⊢
      omega
    have header (t : String) (h : t.toList.length + 1 ≤ width) :
        (headerCounted t).2 ≤ 44 * width^2 * (t.toList.length + 1) := by
      apply Nat.le_trans (headerCounted_cost t)
      rw [Nat.pow_succ (t.toList.length + 1) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h 2))
    have hv := header v (by omega)
    have hm := header m (by omega)
    have hs : charBudget body.flatten ≤ width := by omega
    have htotal := Nat.mul_le_mul_left (44 * width^2) hmass
    simp only [Nat.mul_add, Nat.mul_one] at htotal hv hm
    cases hv' : v.toNat? with
    | none =>
      simp only [headerCounted_result, hv']
      omega
    | some numVars =>
      cases hm' : m.toNat? with
      | none =>
        simp only [headerCounted_result, hv', hm']
        omega
      | some numClauses =>
        have hb := readTokensDecimalCounted_cost numVars [] [] _ width hs
        simp only [headerCounted_result, hv', hm']
        omega
  · simp



/-- Charge each splitter input visit and each element copied out of the accumulator.
The extra unit per emitted segment covers its list entry. -/
private def splitCounted (sep : Char → Bool) : List Char → List Char → List (List Char) × Nat
  | [], acc => ([acc.reverse], acc.length + 1)
  | c :: cs, acc =>
    if sep c then
      let rest := splitCounted sep cs []
      (acc.reverse :: rest.1, rest.2 + acc.length + 2)
    else
      let rest := splitCounted sep cs (c :: acc)
      (rest.1, rest.2 + 1)

private theorem splitCounted_result (sep : Char → Bool) (cs acc : List Char) :
    (splitCounted sep cs acc).1 = List.splitOnPPrepend sep cs acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : sep c = true <;> simp [splitCounted, List.splitOnPPrepend, h, ih]

private theorem splitCounted_cost (sep : Char → Bool) (cs acc : List Char) :
    (splitCounted sep cs acc).2 ≤ 2 * cs.length + acc.length + 1 := by
  induction cs generalizing acc with
  | nil => simp [splitCounted]
  | cons c cs ih =>
    simp only [splitCounted, List.length_cons]
    split
    · have hr := ih []
      simp only [List.length_nil] at hr
      omega
    · have hr := ih (c :: acc)
      simp only [List.length_cons] at hr
      omega

private theorem splitPrepend_segments (sep : Char → Bool) (cs acc : List Char) :
    (List.splitOnPPrepend sep cs acc).length ≤ cs.length + 1 := by
  induction cs generalizing acc with
  | nil => simp [List.splitOnPPrepend]
  | cons c cs ih =>
    by_cases h : sep c = true
    · simpa [List.splitOnPPrepend, h] using Nat.succ_le_succ (ih [])
    · simpa [List.splitOnPPrepend, h] using Nat.le_succ_of_le (ih (c :: acc))

private def tokenRowCounted (row : List Char) : List String × Nat :=
  let stripped := row.filter (· != '\r')
  let split := splitCounted (fun c => c == ' ' || c == '\t') stripped []
  let nonempty := split.1.filter (fun word => !word.isEmpty)
  (nonempty.map String.ofList,
    row.length + 2 * split.2 + split.1.length + nonempty.length + 4 * nonempty.flatten.length + 1)

private theorem tokenRowCounted_result (row : List Char) :
    (tokenRowCounted row).1 = (tokenChars row).map String.ofList := by
  simp only [tokenRowCounted, tokenChars, splitCounted_result, List.splitOnP]

private theorem tokenRowCounted_cost (row : List Char) :
    (tokenRowCounted row).2 ≤ 11 * row.length + 5 := by
  let stripped := row.filter (· != '\r')
  let sep := fun c : Char => c == ' ' || c == '\t'
  let split := splitCounted sep stripped []
  let nonempty := split.1.filter (fun word => !word.isEmpty)
  have hstrip : stripped.length ≤ row.length := List.length_filter_le _ _
  have hsplit : split.2 ≤ 2 * stripped.length + 1 := by
    simpa [split] using splitCounted_cost sep stripped []
  have hseg : split.1.length ≤ stripped.length + 1 := by
    simpa [split, splitCounted_result] using splitPrepend_segments sep stripped []
  have hnon : nonempty.length ≤ split.1.length := List.length_filter_le _ _
  have hflat : nonempty.flatten.length ≤ stripped.length := by
    have aux (xs : List (List Char)) : (xs.filter fun word => !word.isEmpty).flatten = xs.flatten := by
      induction xs with
      | nil => rfl
      | cons x xs ih => cases x <;> simp [ih]
    simp only [nonempty, aux, split, splitCounted_result]
    exact split_flatten_length_le sep stripped
  change row.length + 2 * split.2 + split.1.length + nonempty.length +
    4 * nonempty.flatten.length + 1 ≤ _
  omega

private def tokenRowsCounted : List (List Char) → List (List String) × Nat
  | [] => ([], 0)
  | row :: rest =>
    let one := tokenRowCounted row
    let many := tokenRowsCounted rest
    if !one.1.isEmpty && one.1.head? != some "c" then
      (one.1 :: many.1, one.2 + many.2 + 3)
    else (many.1, one.2 + many.2 + 3)

private theorem tokenRowsCounted_result (rows : List (List Char)) :
    (tokenRowsCounted rows).1 =
      (((rows.map tokenChars).map fun row => row.map String.ofList).filter
        (fun xs => !xs.isEmpty && xs.head? != some "c")) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [tokenRowsCounted, tokenRowCounted_result, List.map_cons, List.filter_cons]
    split <;> simp_all

private theorem tokenRowsCounted_cost (rows : List (List Char)) :
    (tokenRowsCounted rows).2 ≤ 11 * rows.flatten.length + 8 * rows.length := by
  induction rows with
  | nil => simp [tokenRowsCounted]
  | cons row rest ih =>
    have hr := tokenRowCounted_cost row
    simp only [tokenRowsCounted, List.flatten_cons, List.length_append, List.length_cons]
    split <;> omega

/-- Lexer charge in a scan-and-copy model. UTF-8 decoding is charged per
input byte and encoding token characters is charged up to four bytes each. -/
def linesCounted (input : String) : List (List String) × Nat :=
  let split := splitCounted (· == '\n') input.toList []
  let rows := tokenRowsCounted split.1
  (rows.1, 2 * input.utf8ByteSize + split.2 + rows.2)

theorem linesCounted_result (input : String) : (linesCounted input).1 = lines input := by
  simp only [linesCounted, tokenRowsCounted_result, splitCounted_result, lines, List.splitOn, List.splitOnP]

theorem linesCounted_cost (input : String) :
    (linesCounted input).2 ≤ 23 * input.utf8ByteSize + 9 := by
  let sep := fun c : Char => c == '\n'
  let split := splitCounted sep input.toList []
  have hs : split.2 ≤ 2 * input.toList.length + 1 := by
    simpa [split] using splitCounted_cost sep input.toList []
  have hseg : split.1.length ≤ input.toList.length + 1 := by
    simpa [split, splitCounted_result] using splitPrepend_segments sep input.toList []
  have hflat : split.1.flatten.length ≤ input.toList.length := by
    rw [show split.1 = input.toList.splitOnP sep from splitCounted_result sep input.toList []]
    exact split_flatten_length_le sep input.toList
  have hr := tokenRowsCounted_cost split.1
  have hb := chars_le_utf8Bytes input
  change 2 * input.utf8ByteSize + split.2 + (tokenRowsCounted split.1).2 ≤ _
  omega



private theorem Decodes.literal_index_lt {numVars : Nat} {pending values : List Int} {rows : CNF}
    (h : Decodes numVars pending values rows)
    (hv : ∀ x ∈ pending, x ≠ 0 ∧ x.natAbs ≤ numVars) :
    ∀ row ∈ rows, ∀ lit ∈ row, lit.1 < numVars := by
  induction h with
  | done => simp
  | zero _ ih =>
    intro row hr lit hl
    rcases List.mem_cons.mp hr with e | hr
    · subst row
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      have ⟨hn, hb⟩ := hv x hx
      have ha : 0 < x.natAbs := Nat.pos_of_ne_zero (fun hz => hn (Int.natAbs_eq_zero.mp hz))
      change x.natAbs - 1 < numVars
      omega
    · exact ih (by simp) row hr lit hl
  | literal hn hb _ ih =>
    exact ih (by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hv y hy
      · have he := List.mem_singleton.mp hy
        subst y
        exact ⟨hn, hb⟩)

/-- The variable count declared in a DIMACS header does not become a
dense allocation. Each parsed variable label has a representation bounded
by the size of the input text, even if the header uses very large labels. -/
theorem parsedLiteralBits (input : String) (f : CNF) (hp : parseDimacs input = .ok f) :
    ∀ row ∈ f, ∀ lit ∈ row, lit.1 < 2^(4 * input.utf8ByteSize + 1) := by
  obtain ⟨n, count, v, m, body, values, hlines, hv, hm, hvalues, hdec, hcount⟩ :=
    parseDimacs_sound input f hp
  have ht := lines_char_count input
  rw [hlines] at ht
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.flatMap_cons,
    List.length_append] at ht
  have hchars := chars_le_utf8Bytes input
  have htoken : v.toList.length ≤ input.utf8ByteSize := by omega
  have hnum := decimalNatCounted_width v.toList n (show (headerCounted v).1 = some n by simpa using hv)
  have hbound := Nat.lt_of_lt_of_le hnum
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show
      4 * v.toList.length + 1 ≤ 4 * input.utf8ByteSize + 1 by omega))
  intro row hr lit hl
  exact Nat.lt_trans (hdec.literal_index_lt (by simp) row hr lit hl) hbound


end GuardedPooling.Dimacs
