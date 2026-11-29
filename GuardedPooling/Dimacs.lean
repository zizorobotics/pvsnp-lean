import GuardedPooling.CNF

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

end GuardedPooling.Dimacs
