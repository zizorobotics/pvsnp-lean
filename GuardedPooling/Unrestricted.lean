import GuardedPooling.Frontier

/-! A total SAT decision procedure for arbitrary CNF, exposed for 3-CNF by the CLI. -/
namespace GuardedPooling.Unrestricted

private def restrict (x : Nat) (value : Bool) (f : CNF) : CNF :=
  f.filterMap fun row =>
    if row.contains (x, value) then none
    else some (row.filter fun l => l.1 != x)

private def setVar (s : Env) (x : Nat) (value : Bool) : Env :=
  fun y => if y = x then value else s y

private theorem models_restrict (s : Env) (x : Nat) (value : Bool) (f : CNF) :
    Models s (restrict x value f) ↔ Models (setVar s x value) f := by
  constructor
  · intro hs row hr
    by_cases h : (x, value) ∈ row
    · exact ⟨(x, value), h, by simp [setVar]⟩
    · have hf : row.filter (fun l => l.1 != x) ∈ restrict x value f :=
        List.mem_filterMap.mpr ⟨row, hr, by simp [h]⟩
      obtain ⟨l, hl, hv⟩ := hs _ hf
      have hm := List.mem_filter.mp hl
      exact ⟨l, hm.1, by simpa [setVar, show l.1 ≠ x from by simpa using hm.2] using hv⟩
  · intro hs row hr
    obtain ⟨original, ho, he⟩ := List.mem_filterMap.mp hr
    by_cases h : (x, value) ∈ original
    · simp [h] at he
    · have he' : original.filter (fun l => l.1 != x) = row := by
        simpa [List.contains_iff_mem, h] using he
      obtain ⟨⟨y, sign⟩, hl, hv⟩ := hs original ho
      have hn : y ≠ x := by
        intro hy
        subst y
        have hv' : value = sign := by simpa [setVar] using hv
        subst sign
        exact h hl
      rw [← he']
      exact ⟨(y, sign), List.mem_filter.mpr ⟨hl, by simp [hn]⟩,
        by simpa [setVar, hn] using hv⟩

private theorem sat_split (x : Nat) (f : CNF) :
    Sat f ↔ Sat (restrict x false f) ∨ Sat (restrict x true f) := by
  constructor
  · rintro ⟨s, hs⟩
    have he : setVar s x (s x) = s := by
      funext y
      by_cases h : y = x <;> simp [setVar, h]
    have hr := (models_restrict s x (s x) f).mpr (by rw [he]; exact hs)
    cases h : s x
    · exact Or.inl ⟨s, h ▸ hr⟩
    · exact Or.inr ⟨s, h ▸ hr⟩
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · exact ⟨_, (models_restrict s x false f).mp hs⟩
    · exact ⟨_, (models_restrict s x true f).mp hs⟩

private def Covers (keys : List Nat) (f : CNF) : Prop :=
  ∀ row ∈ f, ∀ l ∈ row, l.1 ∈ keys

private theorem covers_restrict {x : Nat} {keys : List Nat} {f : CNF}
    (h : Covers (x :: keys) f) (value : Bool) : Covers keys (restrict x value f) := by
  intro row hr l hl
  obtain ⟨original, ho, he⟩ := List.mem_filterMap.mp hr
  by_cases hd : (x, value) ∈ original
  · simp [hd] at he
  · have he' : original.filter (fun l => l.1 != x) = row := by simpa [hd] using he
    rw [← he'] at hl
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hl
    exact (List.mem_cons.mp (h original ho l hm)).resolve_left (by simpa using hn)

/-- Branch on each occurring variable. Discard satisfied clauses, stop at an
empty clause, and stop once all clauses are satisfied. -/
private def search : List Nat → CNF → Bool
  | [], f => modelCheck (fun _ => false) f
  | x :: keys, f =>
    if f.isEmpty then true
    else if f.contains [] then false
    else search keys (restrict x false f) || search keys (restrict x true f)

private theorem search_exact (keys : List Nat) (f : CNF) (hc : Covers keys f) :
    search keys f = true ↔ Sat f := by
  induction keys generalizing f with
  | nil =>
    rw [search, modelCheck_exact]
    constructor
    · exact fun h => ⟨_, h⟩
    · rintro ⟨s, hs⟩
      apply (models_congr s _ f ?_).mp hs
      intro c h1 l h2
      exact False.elim (by simpa using hc c h1 l h2)
  | cons x keys ih =>
    cases f with
    | nil => simp [search, Sat, Models]
    | cons row rest =>
      by_cases h : [] ∈ row :: rest
      · have hu : ¬ Sat (row :: rest) := by
          rintro ⟨s, hs⟩
          simpa [Holds] using hs [] h
        simp [search, h, hu]
      · simp only [search, List.isEmpty_cons, Bool.false_eq_true, if_false,
          List.contains_iff_mem, h, Bool.or_eq_true]
        rw [ih _ (covers_restrict hc false), ih _ (covers_restrict hc true)]
        exact (sat_split x (row :: rest)).symm

/-- The result is correct for every finite CNF. There is no width restriction. -/
def decideCNF (f : CNF) : Decision f :=
  let keys := (Frontier.vars f).eraseDups
  ⟨search keys f, search_exact keys f (by
    intro row hr l hl
    simp only [keys, List.mem_eraseDups, Frontier.vars, List.mem_flatMap]
    exact ⟨row, hr, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)⟩

/-- Reuse the proved frontier solver when its logarithmic cap admits the input.
For other inputs, exact branching still produces a verdict. -/
def decideWithFrontier (size : Nat) (f : CNF) : Decision f :=
  match Frontier.classify (size + 1).log2 f with
  | some d => d
  | none => decideCNF f

private def disjointVars (left right : CNF) : Bool :=
  let rightVars := Frontier.vars right
  (Frontier.vars left).all fun x => !rightVars.contains x

private theorem sat_append_of_disjoint (left right : CNF)
    (h : disjointVars left right = true) :
    Sat (left ++ right) ↔ Sat left ∧ Sat right := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hl, hr⟩ := (models_append s left right).mp hs
    exact ⟨⟨s, hl⟩, ⟨s, hr⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    let u : Env := fun x => if (Frontier.vars right).contains x then t x else s x
    have occurs {f : CNF} {row : Clause} {l : Lit} (hr : row ∈ f) (hl : l ∈ row) :
        l.1 ∈ Frontier.vars f :=
      List.mem_flatMap.mpr ⟨row, hr, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
    refine ⟨u, (models_append _ _ _).mpr ⟨?_, ?_⟩⟩
    · apply (models_congr s u left ?_).mp hs
      intro row hr l hl
      have hn := List.all_eq_true.mp h l.1 (occurs hr hl)
      have hm : l.1 ∉ Frontier.vars right := by simpa using hn
      simp [u, hm]
    · apply (models_congr t u right ?_).mp ht
      intro row hr l hl
      simp [u, occurs hr hl]

/-- Try rightmost cuts first, keeping the clause order inside each block. -/
private def findCut (f : CNF) : Option Nat :=
  (List.range f.length).reverse.find? fun n =>
    n != 0 && disjointVars (f.take n) (f.drop n)

private theorem findCut_sound {f : CNF} {n : Nat} (h : findCut f = some n) :
    disjointVars (f.take n) (f.drop n) = true := by
  unfold findCut at h
  have hc := List.find?_some h
  exact (Bool.and_eq_true_iff.mp hc).2

private def combine (left right : CNF) (h : disjointVars left right = true)
    (d : Decision right) (other : Unit → Decision left) : Decision (left ++ right) :=
  if hd : d.result = true then
    ⟨(other ()).result, by
      rw [(other ()).correct, sat_append_of_disjoint left right h]
      simp [d.correct.mp hd]⟩
  else
    ⟨false, by simp [sat_append_of_disjoint left right h, mt d.correct.mpr hd]⟩

private def solveBlocks (size : Nat) : Nat → (f : CNF) → Decision f
  | 0, f => decideWithFrontier size f
  | fuel + 1, f =>
    match h : findCut f with
    | none => decideWithFrontier size f
    | some n =>
      List.take_append_drop n f ▸ combine (f.take n) (f.drop n) (findCut_sound h)
        (solveBlocks size fuel (f.drop n)) (fun _ => solveBlocks size fuel (f.take n))

/-- Use exact block decomposition before the frontier solver or branching. -/
def decide (size : Nat) (f : CNF) : Decision f :=
  solveBlocks size f.length f

/-- Charge one unit per candidate cut, reserving all candidates even if the
scan stops early. At each leaf add the counted work of the frontier attempt.
Exact branching and the bit cost of individual operations are separate. -/
def blockCoverCost (size : Nat) : Nat → CNF → Nat
  | 0, f => (Frontier.tableCounted (size + 1).log2 [] f).2
  | fuel + 1, f =>
    f.length + match findCut f with
    | none => (Frontier.tableCounted (size + 1).log2 [] f).2
    | some n => blockCoverCost size fuel (f.drop n) + blockCoverCost size fuel (f.take n)

theorem blockCoverCost_le (size fuel : Nat) (f : CNF) :
    blockCoverCost size fuel f ≤ f.length * (fuel + (size + 1) * (size + 2)) := by
  induction fuel generalizing f with
  | zero => simpa [blockCoverCost] using Frontier.tableCounted_log_bound [] f size
  | succ fuel ih =>
    unfold blockCoverCost
    have hr : fuel + 1 + (size + 1) * (size + 2) =
        (fuel + (size + 1) * (size + 2)) + 1 := by omega
    split
    · have h := Frontier.tableCounted_log_bound [] f size
      rw [hr, Nat.mul_add, Nat.mul_one, Nat.add_comm (f.length * _) f.length]
      exact Nat.add_le_add_left (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_add_left ..))) _
    · rename_i n h
      have hlength : (f.drop n).length + (f.take n).length = f.length := by
        simpa only [List.length_append, Nat.add_comm] using
          congrArg List.length (List.take_append_drop n f)
      calc
        _ ≤ f.length + ((f.drop n).length * (fuel + (size + 1) * (size + 2)) +
              (f.take n).length * (fuel + (size + 1) * (size + 2))) :=
          Nat.add_le_add_left (Nat.add_le_add (ih _) (ih _)) _
        _ = _ := by
          rw [← Nat.add_mul, hlength, hr, Nat.mul_add f.length _ 1, Nat.mul_one, Nat.add_comm]

end GuardedPooling.Unrestricted
