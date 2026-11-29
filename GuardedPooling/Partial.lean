import GuardedPooling.Family

/-! A canonical guarded grid with a bounded suffix of unguarded clauses. -/
namespace GuardedPooling.Partial

private def forced (base side : Nat) (guard left : Bool) (x : Nat) : Option Bool :=
  if x = base then some guard
  else if (if left then base < x ∧ x < base + side + 1
                     else base + side < x ∧ x < base + 2 * side + 1)
       then some (!guard)
       else none

private def extend (base side : Nat) (guard left : Bool) (s : Env) : Env :=
  fun x => (forced base side guard left x).getD (s x)

private theorem extend_grid (base side : Nat) (guard left : Bool) (s : Env) :
    Models (extend base side guard left s) (grid base side) := by
  intro c hc
  obtain ⟨i, hi, ci⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, cj⟩ := List.mem_flatMap.mp ci
  have hi' := (mem_offsets 0 side i).mp hi |>.2
  have hj' := (mem_offsets 0 side j).mp hj |>.2
  have hl : base < leftVar base i ∧ leftVar base i < base + side + 1 := by
    unfold leftVar
    omega
  have hr : base + side < rightVar base side j ∧ rightVar base side j < base + 2 * side + 1 := by
    unfold rightVar
    omega
  have hnl : leftVar base i ≠ base := by omega
  have hnr : rightVar base side j ≠ base := by omega
  simp only [square, List.mem_cons, List.not_mem_nil, or_false] at cj
  rcases cj with rfl | rfl <;> simp only [holds_cons]
  · cases guard
    · cases left
      · exact Or.inr (Or.inr (by simp [extend, forced, hnr, hr, Holds]))
      · exact Or.inr (Or.inl (by simp [extend, forced, hnl, hl]))
    · exact Or.inl (by simp [extend, forced])
  · cases guard
    · exact Or.inl (by simp [extend, forced])
    · cases left
      · exact Or.inr (Or.inr (by simp [extend, forced, hnr, hr, Holds]))
      · exact Or.inr (Or.inl (by simp [extend, forced, hnl, hl]))

private theorem grid_pair (base side i j : Nat) (s : Env) (h : Models s (grid base side))
    (hi : i < side) (hj : j < side) :
    (s (leftVar base i) = !s base) ∨ (s (rightVar base side j) = !s base) := by
  have hmem (c : Clause) (hc : c ∈ square base side i j) : c ∈ grid base side :=
    List.mem_flatMap.mpr ⟨i, (mem_offsets 0 side i).mpr ⟨Nat.zero_le _, by simpa using hi⟩,
      List.mem_flatMap.mpr ⟨j, (mem_offsets 0 side j).mpr ⟨Nat.zero_le _, by simpa using hj⟩, hc⟩⟩
  have hp := h _ (hmem [(base, true), (leftVar base i, true), (rightVar base side j, true)]
    (by simp [square]))
  have hn := h _ (hmem [(base, false), (leftVar base i, false), (rightVar base side j, false)]
    (by simp [square]))
  cases hb : s base
  · simpa [holds_cons, Holds, hb] using hp
  · simpa [holds_cons, Holds, hb] using hn

private theorem grid_mode (base side : Nat) (s : Env) (h : Models s (grid base side)) :
    ∃ left, ∀ x b, forced base side (s base) left x = some b → s x = b := by
  by_cases hl : ∀ i < side, s (leftVar base i) = !s base
  · refine ⟨true, ?_⟩
    intro x b hb
    by_cases hx : x = base
    · subst x; simpa [forced] using hb
    · simp only [forced, hx, if_false, if_true] at hb
      split at hb
      · rename_i hspan
        have hi : x - (base + 1) < side := by omega
        have hvar : leftVar base (x - (base + 1)) = x := by unfold leftVar; omega
        rw [← Option.some.inj hb, ← hvar]
        exact hl _ hi
      · cases hb
  · have hex : ∃ i, i < side ∧ s (leftVar base i) ≠ !s base := by
      by_cases he : ∃ i, i < side ∧ s (leftVar base i) ≠ !s base
      · exact he
      · exact False.elim (hl (fun i hi => Classical.byContradiction fun hbad => he ⟨i, hi, hbad⟩))
    obtain ⟨i, hi, hbad⟩ := hex
    refine ⟨false, ?_⟩
    intro x b hb
    by_cases hx : x = base
    · subst x; simpa [forced] using hb
    · simp only [forced, hx, if_false, Bool.false_eq_true] at hb
      split at hb
      · rename_i hspan
        have hj : x - (base + side + 1) < side := by omega
        have hvar : rightVar base side (x - (base + side + 1)) = x := by unfold rightVar; omega
        rw [← Option.some.inj hb, ← hvar]
        exact (grid_pair base side i _ s h hi hj).resolve_left hbad
      · cases hb

private def consistent (picked : List Lit) : Bool :=
  picked.all fun l => !picked.contains (l.1, !l.2)

private def pickEnv (picked : List Lit) : Env := fun x => picked.contains (x, true)

private theorem pickEnv_matches (picked : List Lit) (h : consistent picked = true) :
    ∀ l ∈ picked, pickEnv picked l.1 = l.2 := by
  rintro ⟨x, b⟩ hm
  cases b
  · have hc := List.all_eq_true.mp h (x, false) hm
    simpa [pickEnv] using hc
  · simpa [pickEnv] using hm

private theorem consistent_of_env (picked : List Lit) (s : Env)
    (h : ∀ l ∈ picked, s l.1 = l.2) : consistent picked = true := by
  apply List.all_eq_true.mpr
  intro l hl
  cases he : picked.contains (l.1, !l.2) with
  | false => rfl
  | true =>
    have ha := h l hl
    have hb := h (l.1, !l.2) (by simpa using he)
    cases l with
    | mk x b => cases b <;> simp_all

private def fits (base side : Nat) (guard left : Bool) (picked : List Lit) : Bool :=
  picked.all fun l =>
    match forced base side guard left l.1 with
    | none => true
    | some b => b == l.2

private def fitsGrid (base side : Nat) (picked : List Lit) : Bool :=
  consistent picked &&
    [(false, false), (false, true), (true, false), (true, true)].any
      (fun (guard, left) => fits base side guard left picked)

private theorem fitsGrid_exact (base side : Nat) (picked : List Lit) :
    fitsGrid base side picked = true ↔
      ∃ s, Models s (grid base side) ∧ (∀ l ∈ picked, s l.1 = l.2) := by
  constructor
  · intro h
    obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨⟨guard, left⟩, _, hf⟩ := List.any_eq_true.mp hs
    refine ⟨extend base side guard left (pickEnv picked),
      extend_grid base side guard left _, ?_⟩
    intro l hl
    have hm := List.all_eq_true.mp hf l hl
    cases he : forced base side guard left l.1 with
    | none => simpa [extend, he] using pickEnv_matches picked hc l hl
    | some b => simpa [extend, he] using hm
  · rintro ⟨s, hg, hp⟩
    obtain ⟨left, hmode⟩ := grid_mode base side s hg
    apply Bool.and_eq_true_iff.mpr
    refine ⟨consistent_of_env picked s hp, List.any_eq_true.mpr ⟨(s base, left), ?_, ?_⟩⟩
    · cases s base <;> cases left <;> simp
    · apply List.all_eq_true.mpr
      intro l hl
      cases he : forced base side (s base) left l.1 with
      | none => rfl
      | some b => simp [← hp l hl, hmode _ _ he]

/-- Choose one satisfied literal per exceptional clause. -/
def search (base side : Nat) : CNF → List Lit → Bool
  | [], picked => fitsGrid base side picked
  | row :: rest, picked => row.any fun l => search base side rest (l :: picked)

private theorem search_exact (base side : Nat) (extra : CNF) (picked : List Lit) :
    search base side extra picked = true ↔
      ∃ s, Models s (grid base side) ∧ Models s extra ∧ (∀ l ∈ picked, s l.1 = l.2) := by
  induction extra generalizing picked with
  | nil => simpa [search, Models] using fitsGrid_exact base side picked
  | cons row rest ih =>
    constructor
    · intro h
      obtain ⟨l, hl, hcall⟩ := List.any_eq_true.mp h
      obtain ⟨s, hg, hr, hp⟩ := (ih _).mp hcall
      refine ⟨s, hg, ?_, fun x hx => hp x (List.mem_cons_of_mem _ hx)⟩
      intro r hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨l, hl, hp l (by simp)⟩
      · exact hr r hmem
    · rintro ⟨s, hg, hm, hp⟩
      obtain ⟨l, hl, hv⟩ := hm row (by simp)
      exact List.any_eq_true.mpr ⟨l, hl, (ih _).mpr
        ⟨s, hg, fun r hr => hm r (List.mem_cons_of_mem _ hr), by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv
          · exact hp _ hx⟩⟩

theorem verdict_exact (base side : Nat) (extra : CNF) :
    search base side extra [] = true ↔ Sat (grid base side ++ extra) := by
  simp only [Sat, models_append]
  simpa using search_exact base side extra []

/-- Upper bound on the number of complete literal selections before short-circuiting. -/
def selectionBound : CNF → Nat
  | [] => 1
  | row :: rest => row.length * selectionBound rest

theorem selectionBound_le (extra : CNF) (h : ∀ row ∈ extra, row.length ≤ 3) :
    selectionBound extra ≤ 3^extra.length := by
  induction extra with
  | nil => simp [selectionBound]
  | cons row rest ih =>
    simpa [selectionBound, Nat.pow_succ, Nat.mul_comm] using
      Nat.mul_le_mul (h row (by simp)) (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

private def gridHeader : CNF → Option (Nat × Nat)
  | [(base, true), (_, true), (right, true)] :: _ => some (base, right - (base + 1))
  | _ => none

/-- A strict 3-CNF clause whose variables omit the grid's guard. -/
def unguardedClause (base : Nat) (row : Clause) : Bool :=
  decide (row.length = 3 ∧ (row.map Prod.fst).Nodup) && row.all (fun l => l.1 != base)

/-- Recognize an in-order grid followed by strict triples that omit its
guard. The cut budget limits the number of exceptional clauses. -/
def classifyGrid (budget : Nat) (f : CNF) : Option (Decision f) := do
  let some (base, side) := gridHeader f | none
  let count := 2 * side * side
  if side < 2 || count > f.length then none else
  let extra := f.drop count
  if extra.length > budget then none else
  if !extra.all (unguardedClause base) then none else
  if h : grid base side ++ extra = f then
    some (h ▸ (⟨search base side extra [], verdict_exact base side extra⟩ :
      Decision (grid base side ++ extra)))
  else none


private theorem grid_head (base side : Nat) (h : 2 ≤ side) :
    ∃ tail, grid base side =
      [(base, true), (leftVar base 0, true), (rightVar base side 0, true)] :: tail := by
  cases side with
  | zero => omega
  | succ n =>
    simp only [grid, offsets, List.flatMap_cons, square, List.cons_append]
    exact ⟨_, rfl⟩


/-- Every formula in the stated Level 2 class is recognized, at any grid size. -/
theorem classifyGrid_complete (budget base side : Nat) (extra : CNF)
    (hs : 2 ≤ side) (hk : extra.length ≤ budget)
    (he : extra.all (unguardedClause base) = true) :
    ∃ d, classifyGrid budget (grid base side ++ extra) = some d := by
  obtain ⟨tail, hh⟩ := grid_head base side hs
  have hhead : gridHeader (grid base side ++ extra) = some (base, side) := by
    rw [hh]
    simp [gridHeader, rightVar]
  have hdrop : (grid base side ++ extra).drop (2 * side * side) = extra := by
    rw [← grid_length base side, List.drop_left]
  simp [classifyGrid, hhead, hdrop, grid_length, Nat.not_lt_of_ge hs,
    Nat.not_lt_of_ge hk, he]

/-- A nonempty exceptional suffix makes a global common guard impossible.
Two grid squares already force any common variable to be the grid guard. -/
theorem no_common_guard (base side : Nat) (extra : CNF) (hs : 2 ≤ side)
    (hne : extra ≠ []) (he : extra.all (unguardedClause base) = true) :
    ¬ ∃ g, ∀ row ∈ grid base side ++ extra, ∃ l ∈ row, l.1 = g := by
  rintro ⟨g, hg⟩
  have squareRow (i j : Nat) (hi : i < side) (hj : j < side) :
      [(base, true), (leftVar base i, true), (rightVar base side j, true)] ∈ grid base side :=
    List.mem_flatMap.mpr ⟨i, (mem_offsets 0 side i).mpr ⟨Nat.zero_le _, by simpa using hi⟩,
      List.mem_flatMap.mpr ⟨j, (mem_offsets 0 side j).mpr ⟨Nat.zero_le _, by simpa using hj⟩,
        by simp [square]⟩⟩
  obtain ⟨l₀, h₀, e₀⟩ := hg _ (List.mem_append_left _ (squareRow 0 0 (by omega) (by omega)))
  obtain ⟨l₁, h₁, e₁⟩ := hg _ (List.mem_append_left _ (squareRow 1 1 (by omega) (by omega)))
  have hbase : g = base := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₀ h₁
    rcases h₀ with rfl | rfl | rfl <;> rcases h₁ with rfl | rfl | rfl <;>
      simp only [leftVar, rightVar] at e₀ e₁ <;> omega
  cases extra with
  | nil => exact hne rfl
  | cons row rest =>
    obtain ⟨l, hl, hx⟩ := hg row (List.mem_append_right _ (by simp))
    have hr := List.all_eq_true.mp he row (by simp)
    have hguard := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).2 l hl
    simp [hx, hbase] at hguard



private def anyCounted {α : Type} (test : α → Bool × Nat) : List α → Bool × Nat
  | [] => (false, 0)
  | x :: xs =>
    let current := test x
    if current.1 then current
    else
      let rest := anyCounted test xs
      (rest.1, current.2 + rest.2)

private theorem anyCounted_result {α : Type} (test : α → Bool × Nat) (xs : List α) :
    (anyCounted test xs).1 = xs.any (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : (test x).1 <;> simp [anyCounted, ih, hx]

private theorem anyCounted_le {α : Type} (test : α → Bool × Nat) (xs : List α) (bound : Nat)
    (h : ∀ x ∈ xs, (test x).2 ≤ bound) :
    (anyCounted test xs).2 ≤ xs.length * bound := by
  induction xs with
  | nil => simp [anyCounted]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [anyCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

/-- Count each complete literal selection actually tested, with the same
short-circuit order as the executable search. -/
def searchCounted (base side : Nat) : CNF → List Lit → Bool × Nat
  | [], picked => (fitsGrid base side picked, 1)
  | row :: rest, picked => anyCounted (fun l => searchCounted base side rest (l :: picked)) row

theorem searchCounted_result (base side : Nat) (extra : CNF) (picked : List Lit) :
    (searchCounted base side extra picked).1 = search base side extra picked := by
  induction extra generalizing picked with
  | nil => rfl
  | cons row rest ih => simp only [searchCounted, anyCounted_result, search, ih]

theorem searchCounted_le (base side : Nat) (extra : CNF) (picked : List Lit) :
    (searchCounted base side extra picked).2 ≤ selectionBound extra := by
  induction extra generalizing picked with
  | nil => simp [searchCounted, selectionBound]
  | cons row rest ih => exact anyCounted_le _ _ _ (fun l _ => ih (l :: picked))

theorem searchCounted_budget (base side : Nat) (extra : CNF) (budget : Nat)
    (hk : extra.length ≤ budget) (h : extra.all (unguardedClause base) = true) :
    (searchCounted base side extra []).2 ≤ 3^budget := by
  have hw : ∀ row ∈ extra, row.length ≤ 3 := by
    intro row hr
    have hrow := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h row hr)).1
    have hw : row.length = 3 ∧ (row.map Prod.fst).Nodup := of_decide_eq_true hrow
    exact Nat.le_of_eq hw.1
  exact Nat.le_trans (searchCounted_le _ _ _ _) (Nat.le_trans (selectionBound_le _ hw)
    (Nat.pow_le_pow_right (by decide) hk))



/-- Extend the existing canonical family by the bounded-exception grid class. -/
def classify (budget : Nat) (f : CNF) : Option (Decision f) :=
  (classifyGrid budget f).orElse fun _ => GuardedPooling.classify f

theorem classify_complete (budget base side : Nat) (extra : CNF)
    (hs : 2 ≤ side) (hk : extra.length ≤ budget)
    (he : extra.all (unguardedClause base) = true) :
    ∃ d, classify budget (grid base side ++ extra) = some d := by
  obtain ⟨d, hd⟩ := classifyGrid_complete budget base side extra hs hk he
  exact ⟨d, by simp [classify, hd]⟩

theorem classify_guarded (budget : Nat) (blocks : List Block) :
    ∃ d, classify budget (family 0 blocks) = some d := by
  cases h : classifyGrid budget (family 0 blocks) with
  | none => exact ⟨decideFamily 0 blocks, by simp [classify, h, GuardedPooling.classify_complete]⟩
  | some d => exact ⟨d, by simp [classify, h]⟩

/-- The extended grid and its exceptional suffix are strict 3-CNF. -/
theorem strict3CNF (base side : Nat) (extra : CNF) (hs : 2 ≤ side)
    (he : extra.all (unguardedClause base) = true) :
    Strict3CNF (grid base side ++ extra) := by
  have hside : side - 2 + 2 = side := by omega
  have hg : Strict3CNF (grid base side) := by
    simpa [family, block, Block.side, hside] using family_strict base [⟨side - 2, false⟩]
  intro row hr
  rcases List.mem_append.mp hr with hg' | he'
  · exact hg row hg'
  · exact of_decide_eq_true ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp he row he')).1)

/-- An exception budget may grow logarithmically while the number of
tested literal selections stays quadratic in the chosen size measure. -/
theorem searchCounted_log_budget (base side : Nat) (extra : CNF) (size : Nat)
    (hk : extra.length ≤ (size + 1).log2) (he : extra.all (unguardedClause base) = true) :
    (searchCounted base side extra []).2 ≤ (size + 1)^2 := by
  let k := (size + 1).log2
  have hc := searchCounted_budget base side extra k hk he
  have hpow : (2 : Nat)^k ≤ size + 1 := Nat.log2_self_le (by omega)
  calc
    _ ≤ 3^k := hc
    _ ≤ 4^k := Nat.pow_le_pow_left (by decide) k
    _ = (2^k)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hpow 2


end GuardedPooling.Partial

