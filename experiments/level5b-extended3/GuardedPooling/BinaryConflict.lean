import GuardedPooling.Frontier

/-! Polynomial refutation by implication reachability in binary consequences. -/
namespace GuardedPooling.BinaryConflict

private def flip (l : Lit) : Lit := (l.1, !l.2)

private def holdsLit (s : Env) (l : Lit) : Prop := s l.1 = l.2

private theorem flip_exact (s : Env) (l : Lit) :
    holdsLit s (flip l) ↔ ¬ holdsLit s l := by
  obtain ⟨x, b⟩ := l
  cases b <;> cases h : s x <;> simp [holdsLit, flip, h]

private def binary (f : CNF) : Clause → Option (Lit × Lit)
  | [a, b] => some (a, b)
  | [a, b, p] => if f.contains [a, b, flip p] then some (a, b) else none
  | _ => none

private theorem binary_sound {f : CNF} {s : Env} (hs : Models s f)
    {row : Clause} (hr : row ∈ f) {a b : Lit} (h : binary f row = some (a, b)) :
    holdsLit s a ∨ holdsLit s b := by
  cases row with
  | nil => simp [binary] at h
  | cons x row =>
    cases row with
    | nil => simp [binary] at h
    | cons y row =>
      cases row with
      | nil =>
        simp [binary] at h
        rcases h with ⟨rfl, rfl⟩
        simpa [holds_cons, Holds, holdsLit] using hs _ hr
      | cons z row =>
        cases row with
        | cons w rest => simp [binary] at h
        | nil =>
          simp only [binary] at h
          split at h
          · rename_i hp
            simp at h
            rcases h with ⟨rfl, rfl⟩
            have h1 : holdsLit s x ∨ holdsLit s y ∨ holdsLit s z := by
              simpa [holds_cons, Holds, holdsLit] using hs _ hr
            have h2 : holdsLit s x ∨ holdsLit s y ∨ holdsLit s (flip z) := by
              simpa [holds_cons, Holds, holdsLit] using hs _ (List.contains_iff_mem.mp hp)
            rw [flip_exact] at h2
            rcases h1 with hx | hy | hz
            · exact Or.inl hx
            · exact Or.inr hy
            · rcases h2 with hx | hy | hn
              · exact Or.inl hx
              · exact Or.inr hy
              · exact False.elim (hn hz)
          · contradiction

private abbrev Edge := Lit × Lit

private def edges (f : CNF) : List Edge :=
  (f.filterMap (binary f)).flatMap fun (a, b) => [(flip a, b), (flip b, a)]

private theorem edge_sound {f : CNF} {s : Env} (hs : Models s f)
    {e : Edge} (he : e ∈ edges f) (h : holdsLit s e.1) : holdsLit s e.2 := by
  obtain ⟨⟨a, b⟩, hab, hm⟩ := List.mem_flatMap.mp he
  obtain ⟨r, hr, hb⟩ := List.mem_filterMap.mp hab
  have hd := binary_sound hs hr hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hd.resolve_left ((flip_exact s a).mp h)
  · exact hd.resolve_right ((flip_exact s b).mp h)

private def grow (es : List Edge) (known : List Lit) : List Lit :=
  (known ++ (es.filterMap fun (src, dst) => if known.contains src then some dst else none)).eraseDups

private def reachable (es : List Edge) : Nat → List Lit → List Lit
  | 0, known => known
  | fuel + 1, known =>
    let next := grow es known
    if next.length = known.length then known else reachable es fuel next

private theorem reachable_sound {f : CNF} {s : Env} (hs : Models s f)
    (fuel : Nat) (known : List Lit) (hk : ∀ l ∈ known, holdsLit s l) :
    ∀ l ∈ reachable (edges f) fuel known, holdsLit s l := by
  induction fuel generalizing known with
  | zero => exact hk
  | succ fuel ih =>
    simp only [reachable]
    split
    · exact hk
    · apply ih
      intro l hl
      simp only [grow, List.mem_eraseDups, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hk l hl
      · obtain ⟨⟨src, dst⟩, he, hd⟩ := List.mem_filterMap.mp hl
        split at hd
        · rename_i hc
          have hsd := edge_sound hs he (hk src (List.contains_iff_mem.mp hc))
          cases Option.some.inj hd
          exact hsd
        · contradiction

private def contradictoryAt (es : List Edge) (fuel x : Nat) : Bool :=
  (reachable es fuel [(x, true)]).contains (x, false) &&
  (reachable es fuel [(x, false)]).contains (x, true)

/-- Check for mutually reachable opposite signs in the extracted implication graph. -/
def detects (f : CNF) : Bool :=
  let es := edges f
  let keys := (Frontier.vars f).eraseDups
  keys.any (contradictoryAt es (2 * keys.length))

theorem detects_sound (f : CNF) (h : detects f = true) : ¬ Sat f := by
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
  obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp hx
  rintro ⟨s, hs⟩
  cases hv : s x
  · have hc := reachable_sound hs _ [(x, false)] (by
      intro l hl
      simpa [holdsLit, List.mem_singleton.mp hl] using hv) _ (List.contains_iff_mem.mp hf)
    simp [holdsLit, hv] at hc
  · have hc := reachable_sound hs _ [(x, true)] (by
      intro l hl
      simpa [holdsLit, List.mem_singleton.mp hl] using hv) _ (List.contains_iff_mem.mp ht)
    simp [holdsLit, hv] at hc

private theorem edges_length_le (f : CNF) : (edges f).length ≤ 2 * f.length := by
  have h (rows : List (Lit × Lit)) :
      (rows.flatMap fun (a, b) => [(flip a, b), (flip b, a)]).length = 2 * rows.length := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨a, b⟩ := row
      simp [List.flatMap_cons, ih, Nat.mul_add, Nat.add_comm] <;> omega
  exact Nat.le_trans (Nat.le_of_eq (h _)) (Nat.mul_le_mul_left _ (List.length_filterMap_le _ _))

/-- Reserve two reachability traversals per key and all edge visits at each
iteration. Binary extraction and the bit cost of visits are separate. -/
def reachEdgeBudget (f : CNF) : Nat :=
  let n := (Frontier.vars f).eraseDups.length
  n * 2 * (2 * n) * (edges f).length

theorem reachEdgeBudget_le (f : CNF) :
    reachEdgeBudget f ≤ 8 * (Frontier.vars f).eraseDups.length ^ 2 * f.length := by
  unfold reachEdgeBudget
  refine Nat.le_trans (Nat.mul_le_mul_left _ (edges_length_le f)) ?_
  have scale (n m : Nat) : n * 2 * (2 * n) * (2 * m) = 8 * n ^ 2 * m := by
    calc
      _ = (2 * 2 * 2) * (n * n) * m := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = _ := by rw [Nat.pow_two]
  exact Nat.le_of_eq (scale _ _)

private def resolveBinary (pivot kept : Lit) (row : Clause) : Option Clause :=
  if row.length ≤ 3 ∧ flip pivot ∈ row then
    some (kept :: row.filter (· != flip pivot))
  else none

private theorem resolveBinary_sound {s : Env} {pivot kept : Lit} {row out : Clause}
    (hb : holdsLit s pivot ∨ holdsLit s kept) (hr : Holds s row)
    (h : resolveBinary pivot kept row = some out) : Holds s out := by
  unfold resolveBinary at h
  split at h
  · cases Option.some.inj h
    apply (holds_cons _ _ _).mpr
    rcases hb with hp | hk
    · right
      obtain ⟨l, hl, hv⟩ := hr
      have hn : l ≠ flip pivot := by
        intro he
        subst l
        exact ((flip_exact s pivot).mp hv) hp
      exact ⟨l, List.mem_filter.mpr ⟨hl, by simp [hn]⟩, hv⟩
    · exact Or.inl hk
  · contradiction

private def derived (f : CNF) (p : Lit × Lit) : CNF :=
  f.filterMap (resolveBinary p.1 p.2) ++ f.filterMap (resolveBinary p.2 p.1)

/-- A single round of width-three resolution using extracted binary clauses.
Only consequences of the original CNF are added. -/
def addResolvents (f : CNF) : CNF :=
  f ++ (f.filterMap (binary f)).flatMap (derived f)

theorem addResolvents_exact (f : CNF) : Sat (addResolvents f) ↔ Sat f := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun row hr => hs row (List.mem_append_left _ hr)⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    intro row hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hs row hr
    · obtain ⟨⟨p, q⟩, hp, hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨source, hc, hb⟩ := List.mem_filterMap.mp hp
      have hbinary := binary_sound hs hc hb
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨original, ho, he⟩ := List.mem_filterMap.mp hm
        exact resolveBinary_sound hbinary (hs original ho) he
      · obtain ⟨original, ho, he⟩ := List.mem_filterMap.mp hm
        exact resolveBinary_sound (Or.symm hbinary) (hs original ho) he

theorem addResolvents_length_le (f : CNF) :
    (addResolvents f).length ≤ f.length + f.length * (2 * f.length) := by
  have perPair (p : Lit × Lit) : (derived f p).length ≤ 2 * f.length := by
    simpa [derived, Nat.two_mul] using
      Nat.add_le_add (List.length_filterMap_le (resolveBinary p.1 p.2) f)
        (List.length_filterMap_le (resolveBinary p.2 p.1) f)
  have total (ps : List (Lit × Lit)) :
      (ps.flatMap (derived f)).length ≤ ps.length * (2 * f.length) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simpa [List.flatMap_cons, Nat.add_mul, Nat.add_comm] using Nat.add_le_add (perPair p) ih
  simpa only [addResolvents, List.length_append] using Nat.add_le_add_left
    (Nat.le_trans (total (f.filterMap (binary f)))
      (Nat.mul_le_mul_right _ (List.length_filterMap_le (binary f) f))) f.length

end GuardedPooling.BinaryConflict
