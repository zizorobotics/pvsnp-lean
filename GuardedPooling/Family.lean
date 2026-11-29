import GuardedPooling.CNF

/-! The manuscript's strict guarded grids and independent products of grids. -/
namespace GuardedPooling

def leftVar (base i : Nat) : Nat := base + 1 + i
def rightVar (base n j : Nat) : Nat := base + 1 + n + j
def nextBase (base n : Nat) : Nat := base + 2 * n + 5

def square (base n i j : Nat) : CNF :=
  [[(base, true), (leftVar base i, true), (rightVar base n j, true)],
   [(base, false), (leftVar base i, false), (rightVar base n j, false)]]

def offsets (start : Nat) : Nat → List Nat
  | 0 => []
  | count + 1 => start :: offsets (start + 1) count

theorem mem_offsets (start count i : Nat) :
    i ∈ offsets start count ↔ start ≤ i ∧ i < start + count := by
  induction count generalizing start with
  | zero => simp [offsets]
  | succ count ih => simp [offsets, ih]; omega

theorem offsets_length (start count : Nat) : (offsets start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp [offsets, ih]

def grid (base n : Nat) : CNF :=
  (offsets 0 n).flatMap fun i =>
    (offsets 0 n).flatMap fun j => square base n i j

private theorem flatMap_length_const {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (h : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [h, ih, Nat.add_mul, Nat.add_comm]

theorem grid_length (base n : Nat) : (grid base n).length = 2 * n * n := by
  unfold grid
  rw [flatMap_length_const _ _ (n * 2)]
  · rw [offsets_length]
    ac_rfl
  · intro i
    rw [flatMap_length_const _ _ 2]
    · rw [offsets_length]
    · intro j; rfl

def pad (fresh : Nat) (c : Clause) : CNF :=
  [(fresh, true) :: c, (fresh, false) :: c]

def challenges (base n : Nat) : CNF :=
  ((pad (base + 2 * n + 1) [(base, true), (leftVar base 0, false)] ++
  pad (base + 2 * n + 2) [(base, true), (rightVar base n 0, false)]) ++
  pad (base + 2 * n + 3) [(base, false), (leftVar base 1, true)]) ++
  pad (base + 2 * n + 4) [(base, false), (rightVar base n 1, true)]

structure Block where
  extra : Nat
  blocked : Bool
  deriving BEq, Repr

def Block.side (b : Block) : Nat := b.extra + 2

def block (base : Nat) (b : Block) : CNF :=
  grid base b.side ++ if b.blocked then challenges base b.side else []

theorem grid_model (base n : Nat) : Models (fun x => x != base) (grid base n) := by
  intro c hc
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  simp only [square, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · have h : leftVar base i ≠ base := by unfold leftVar; omega
    exact ⟨(leftVar base i, true), by simp, by simp [h]⟩
  · exact ⟨(base, false), by simp, by simp⟩

private theorem grid_at {base n i j : Nat} (s : Env) (h : Models s (grid base n))
    (hi : i < n) (hj : j < n) : Models s (square base n i j) := by
  intro c hc
  exact h c (List.mem_flatMap.mpr
    ⟨i, (mem_offsets 0 n i).mpr ⟨Nat.zero_le _, by simpa using hi⟩,
      List.mem_flatMap.mpr ⟨j, (mem_offsets 0 n j).mpr ⟨Nat.zero_le _, by simpa using hj⟩, hc⟩⟩)

private theorem holds_pair (s : Env) (l r : Lit) :
    Holds s [l, r] ↔ s l.1 = l.2 ∨ s r.1 = r.2 := by
  simp [Holds]

theorem blocked_unsat (base n : Nat) (hn : 2 ≤ n) :
    ¬ Sat (grid base n ++ challenges base n) := by
  rintro ⟨s, hs⟩
  obtain ⟨hg, hc⟩ := (models_append s _ _).mp hs
  unfold challenges at hc
  rw [models_append, models_append, models_append] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hc
  have e₁ := (holds_pair s _ _).mp ((pad_exact s _ _).mp h₁)
  have e₂ := (holds_pair s _ _).mp ((pad_exact s _ _).mp h₂)
  have e₃ := (holds_pair s _ _).mp ((pad_exact s _ _).mp h₃)
  have e₄ := (holds_pair s _ _).mp ((pad_exact s _ _).mp h₄)
  cases e : s base
  · have h := grid_at s hg (i := 0) (j := 0) (by omega) (by omega)
    have row : Holds s [(base, true), (leftVar base 0, true), (rightVar base n 0, true)] :=
      h _ (by simp [square])
    simp [Holds, e] at row e₁ e₂
    simp_all
  · have h := grid_at s hg (i := 1) (j := 1) (by omega) (by omega)
    have row : Holds s [(base, false), (leftVar base 1, false), (rightVar base n 1, false)] :=
      h _ (by simp [square])
    simp [Holds, e] at row e₃ e₄
    simp_all

theorem block_exact (base : Nat) (b : Block) : (!b.blocked) = true ↔ Sat (block base b) := by
  cases h : b.blocked
  · simp [h, block, Sat]
    exact ⟨_, grid_model base b.side⟩
  · have hn : 2 ≤ b.side := by unfold Block.side; omega
    simpa [h, block] using blocked_unsat base b.side hn

private theorem literal_bounds (base : Nat) (b : Block) :
    ∀ c ∈ block base b, ∀ l ∈ c, base ≤ l.1 ∧ l.1 < nextBase base b.side := by
  intro c hc l hl
  have hn : 2 ≤ b.side := by unfold Block.side; omega
  rw [block, List.mem_append] at hc
  rcases hc with h | h
  · obtain ⟨i, hi, ci⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, cj⟩ := List.mem_flatMap.mp ci
    have iBound := ((mem_offsets 0 b.side i).mp hi).2
    have jBound := ((mem_offsets 0 b.side j).mp hj).2
    simp only [square, List.mem_cons, List.not_mem_nil, or_false] at cj
    rcases cj with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;>
      simp [leftVar, rightVar, nextBase] <;> omega
  · cases e : b.blocked
    · simp [e] at h
    · simp only [e, if_true, challenges, List.mem_append, pad, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl) <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;>
        simp [leftVar, rightVar, nextBase] <;> omega

def family (base : Nat) : List Block → CNF
  | [] => []
  | b :: bs => block base b ++ family (nextBase base b.side) bs

def Strict3CNF (f : CNF) : Prop :=
  ∀ c ∈ f, c.length = 3 ∧ (c.map Prod.fst).Nodup

private theorem strict_row (l m r : Lit)
    (hlm : l.1 ≠ m.1) (hlr : l.1 ≠ r.1) (hmr : m.1 ≠ r.1) :
    [l, m, r].length = 3 ∧ ([l, m, r].map Prod.fst).Nodup := by
  simp [hlm, hlr, hmr]

private theorem block_strict (base : Nat) (b : Block) : Strict3CNF (block base b) := by
  intro c hc
  have hn : 2 ≤ b.side := by unfold Block.side; omega
  rw [block, List.mem_append] at hc
  rcases hc with h | h
  · obtain ⟨i, hi, ci⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, cj⟩ := List.mem_flatMap.mp ci
    have iBound := ((mem_offsets 0 b.side i).mp hi).2
    simp only [square, List.mem_cons, List.not_mem_nil, or_false] at cj
    rcases cj with rfl | rfl <;> apply strict_row <;>
      simp [leftVar, rightVar] <;> omega
  · cases e : b.blocked
    · simp [e] at h
    · simp only [e, if_true, challenges, List.mem_append, pad, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl) <;>
        apply strict_row <;> simp [leftVar, rightVar] <;> omega

theorem family_strict (base : Nat) (bs : List Block) : Strict3CNF (family base bs) := by
  induction bs generalizing base with
  | nil => simp [Strict3CNF, family]
  | cons b bs ih =>
    intro c hc
    rw [family, List.mem_append] at hc
    rcases hc with hc | hc
    · exact block_strict base b c hc
    · exact ih _ c hc

private theorem family_lower (base : Nat) (bs : List Block) :
    ∀ c ∈ family base bs, ∀ l ∈ c, base ≤ l.1 := by
  induction bs generalizing base with
  | nil => simp [family]
  | cons b bs ih =>
    intro c hc l hl
    rw [family, List.mem_append] at hc
    rcases hc with hc | hc
    · exact (literal_bounds base b c hc l hl).1
    · have h := ih (nextBase base b.side) c hc l hl
      unfold nextBase at h
      omega

def familyVerdict (bs : List Block) : Bool := bs.all fun b => !b.blocked

/-- Every list of independently guarded blocks, at every side length. -/
theorem family_exact (base : Nat) (bs : List Block) :
    familyVerdict bs = true ↔ Sat (family base bs) := by
  induction bs generalizing base with
  | nil =>
    simp [familyVerdict, family, Sat, Models]
  | cons b bs ih =>
    have h := interval_product (block base b) (family (nextBase base b.side) bs)
      (nextBase base b.side) (fun c hc l hl => (literal_bounds base b c hc l hl).2)
      (family_lower _ _)
    rw [family, h, ← block_exact, ← ih]
    simp [familyVerdict, Bool.and_eq_true]

def decideFamily (base : Nat) (bs : List Block) : Decision (family base bs) :=
  ⟨familyVerdict bs, family_exact base bs⟩

/-- Check a raw CNF against its structured description before using the family theorem. -/
def decideRaw (f : CNF) (bs : List Block) : Option (Decision f) :=
  if h : family 0 bs = f then some (h ▸ decideFamily 0 bs) else none

theorem decideRaw_complete (bs : List Block) :
    decideRaw (family 0 bs) bs = some (decideFamily 0 bs) := by
  simp [decideRaw]

theorem decideRaw_exact (f : CNF) (bs : List Block) (d : Decision f)
    (_ : decideRaw f bs = some d) : d.result = true ↔ Sat f :=
  d.correct

private theorem grid_cons (base n : Nat) (hn : 2 ≤ n) :
    ∃ tail, grid base n =
      [(base, true), (leftVar base 0, true), (rightVar base n 0, true)] :: tail := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [grid, offsets, List.flatMap_cons, square, List.cons_append]
    exact ⟨_, rfl⟩

private theorem drop_prefix {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [ih]

theorem block_length (base : Nat) (b : Block) :
    (block base b).length = 2 * b.side * b.side + if b.blocked then 8 else 0 := by
  cases h : b.blocked <;> simp [block, h, grid_length, challenges, pad]

theorem family_lengths (base : Nat) (bs : List Block) :
    (family base bs).length = (bs.map fun b =>
      2 * b.side * b.side + if b.blocked then 8 else 0).sum := by
  induction bs generalizing base with
  | nil => rfl
  | cons b bs ih => simp [family, block_length, ih]

theorem family_count_le (base : Nat) (bs : List Block) : bs.length ≤ (family base bs).length := by
  induction bs generalizing base with
  | nil => simp [family]
  | cons b bs ih =>
    have ht := ih (nextBase base b.side)
    have hn : 0 < 2 * b.side * b.side := by
      apply Nat.mul_pos
      · apply Nat.mul_pos <;> simp [Block.side]
      · simp [Block.side]
    simp only [family, List.length_append, block_length, List.length_cons]
    omega

private def firstVariable (f : CNF) : Option Nat :=
  (f.head?.bind List.head?).map Prod.fst

private theorem first_family (base : Nat) (bs : List Block) :
    firstVariable (family base bs) = if bs.isEmpty then none else some base := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have hn : 2 ≤ b.side := by unfold Block.side; omega
    obtain ⟨tail, ht⟩ := grid_cons base b.side hn
    simp [firstVariable, family, block, ht]

/-- Recover the canonical description from the first row of each block.
    The final equality check in `decideRaw` validates the recovered description. -/
def inferBlocks (base : Nat) (f : CNF) (remaining fuel : Nat) : Option (List Block) :=
  match f, fuel with
  | [], _ => some []
  | ([(g, true), (_, true), (r, true)] :: _), fuel + 1 => do
    let side := r - (g + 1)
    let count := 2 * side * side
    if g != base || decide (side < 2) || decide (count > remaining) then none else
      let tail := f.drop count
      let extra := side - 2
      let blocked := firstVariable tail == some (base + 2 * side + 1)
      let padding := if blocked then 8 else 0
      let rest := tail.drop padding
      let bs ← inferBlocks (nextBase base side) rest (remaining - count - padding) fuel
      pure (⟨extra, blocked⟩ :: bs)
  | _, _ => none

private theorem infer_step (base side remaining fuel : Nat) (f : CNF)
    (hf : ∃ tail, f =
      [(base, true), (leftVar base 0, true), (rightVar base side 0, true)] :: tail)
    (hside : 2 ≤ side) (hlen : 2 * side * side ≤ remaining) :
    inferBlocks base f remaining (fuel + 1) = (do
      let tail := f.drop (2 * side * side)
      let blocked := firstVariable tail == some (base + 2 * side + 1)
      let padding := if blocked then 8 else 0
      let bs ← inferBlocks (nextBase base side) (tail.drop padding)
        (remaining - 2 * side * side - padding) fuel
      pure (⟨side - 2, blocked⟩ :: bs)) := by
  obtain ⟨tail, rfl⟩ := hf
  have hright : rightVar base side 0 - (base + 1) = side := by
    unfold rightVar
    omega
  simp [inferBlocks, hright, Nat.not_lt_of_ge hside, Nat.not_lt_of_ge hlen]

/-- No size cap or failed recognition on any canonical family member. -/
theorem infer_family (base : Nat) (bs : List Block) (fuel : Nat) (hf : bs.length ≤ fuel) :
    inferBlocks base (family base bs) (family base bs).length fuel = some bs := by
  induction bs generalizing base fuel with
  | nil => cases fuel <;> rfl
  | cons b bs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hmore : bs.length ≤ fuel := by simpa using hf
      have hn : 2 ≤ b.side := by unfold Block.side; omega
      obtain ⟨tail, ht⟩ := grid_cons base b.side hn
      let rest := family (nextBase base b.side) bs
      let pads := if b.blocked then challenges base b.side else []
      have hform : family base (b :: bs) = grid base b.side ++ (pads ++ rest) := by
        simp [family, block, pads, rest, List.append_assoc]
      have hhead : ∃ t, family base (b :: bs) =
          [(base, true), (leftVar base 0, true), (rightVar base b.side 0, true)] :: t := by
        rw [hform, ht]
        exact ⟨_, rfl⟩
      have hlen : 2 * b.side * b.side ≤ (family base (b :: bs)).length := by
        simp [hform, grid_length]
      have hdrop : (family base (b :: bs)).drop (2 * b.side * b.side) = pads ++ rest := by
        rw [hform, ← grid_length base, drop_prefix]
      have hextra : b.side - 2 = b.extra := by simp [Block.side]
      have heta : (⟨b.extra, b.blocked⟩ : Block) = b := by cases b; rfl
      rw [infer_step _ _ _ _ _ hhead hn hlen, hdrop]
      have hcall := ih (nextBase base b.side) fuel hmore
      cases hb : b.blocked
      · have hne : nextBase base b.side ≠ base + 2 * b.side + 1 := by
          unfold nextBase
          omega
        have hfirst : (firstVariable rest == some (base + 2 * b.side + 1)) = false := by
          cases bs <;> simp [rest, first_family, hne]
        have hsize : (family base (b :: bs)).length - 2 * b.side * b.side = rest.length := by
          simp [hform, pads, hb, grid_length]
        simp [pads, hb, hfirst, hsize, hcall, rest, hextra]
        simpa [hb] using heta
      · have hfirst : firstVariable (challenges base b.side ++ rest) =
            some (base + 2 * b.side + 1) := rfl
        have hdropPads : (challenges base b.side ++ rest).drop 8 = rest := by
          exact drop_prefix (challenges base b.side) rest
        have hsize : (family base (b :: bs)).length - 2 * b.side * b.side - 8 = rest.length := by
          simp [hform, pads, hb, grid_length, challenges, pad]
        simp [pads, hb, hfirst, hsize, hdropPads, hcall, rest, hextra]
        simpa [hb] using heta

def classify (f : CNF) : Option (Decision f) := do
  let bs ← inferBlocks 0 f f.length f.length
  decideRaw f bs

theorem classify_exact (f : CNF) (d : Decision f) (_ : classify f = some d) :
    d.result = true ↔ Sat f :=
  d.correct

theorem classify_complete (bs : List Block) :
    classify (family 0 bs) = some (decideFamily 0 bs) := by
  unfold classify
  rw [infer_family _ _ _ (family_count_le 0 bs)]
  exact decideRaw_complete bs

theorem classify_membership (f : CNF) :
    (classify f).isSome = true ↔ ∃ bs, f = family 0 bs := by
  constructor
  · intro h
    cases hi : inferBlocks 0 f f.length f.length with
    | none => simp [classify, hi] at h
    | some bs =>
      by_cases he : family 0 bs = f
      · exact ⟨bs, he.symm⟩
      · simp [classify, hi, decideRaw, he] at h
  · rintro ⟨bs, rfl⟩
    simp [classify_complete]

/-- Both verdicts occur on accepted strict 3-CNFs of arbitrarily large clause count. -/
theorem unbounded (minClauses : Nat) (verdict : Bool) :
    ∃ f : CNF, ∃ d : Decision f,
      minClauses ≤ f.length ∧ Strict3CNF f ∧ classify f = some d ∧ d.result = verdict := by
  let b : Block := ⟨0, !verdict⟩
  let bs := List.replicate (minClauses + 1) b
  refine ⟨family 0 bs, decideFamily 0 bs, ?_, family_strict 0 bs, classify_complete bs, ?_⟩
  · change minClauses ≤ (family 0 bs).length
    have h := family_count_le 0 bs
    have hs : bs.length = minClauses + 1 := by simp [bs]
    rw [hs] at h
    omega
  · cases verdict <;> simp [decideFamily, familyVerdict, bs, b]

end GuardedPooling
