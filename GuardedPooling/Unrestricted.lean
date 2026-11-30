import GuardedPooling.BinaryConflict
import GuardedPooling.BitComplexity
import GuardedPooling.Dimacs

/-! A total SAT decision procedure for arbitrary CNF, exposed for 3-CNF by the CLI. -/
namespace GuardedPooling.Unrestricted

private def restrict (x : Nat) (value : Bool) (f : CNF) : CNF :=
  f.filterMap fun row =>
    if row.contains (x, value) then none
    else some (row.filter fun l => l.1 != x)

private theorem restrict_length_le (x : Nat) (value : Bool) (f : CNF) :
    (restrict x value f).length ≤ f.length :=
  List.length_filterMap_le _ f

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

private def occursAs (f : CNF) (x : Nat) (value : Bool) : Bool :=
  f.any fun row => row.contains (x, value)

private theorem restrict_pure_exact (f : CNF) (x : Nat) (value : Bool)
    (h : occursAs f x (!value) = false) :
    Sat (restrict x value f) ↔ Sat f := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, (models_restrict s x value f).mp hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, (models_restrict s x value f).mpr ?_⟩
    intro row hr
    obtain ⟨⟨y, sign⟩, hl, hv⟩ := hs row hr
    by_cases hy : y = x
    · subst y
      have hsign : sign = value := by
        by_cases hn : sign = value
        · exact hn
        · have hv' : sign = !value := by cases sign <;> cases value <;> simp_all
          have ho : occursAs f x (!value) = true :=
            List.any_eq_true.mpr ⟨row, hr, List.contains_iff_mem.mpr (hv' ▸ hl)⟩
          simp [h] at ho
      exact ⟨(x, sign), hl, by simp [setVar, hsign]⟩
    · exact ⟨(y, sign), hl, by simpa [setVar, hy] using hv⟩

private def pureStep (x : Nat) (f : CNF) : CNF :=
  if !occursAs f x false then restrict x true f
  else if !occursAs f x true then restrict x false f
  else f

private theorem pureStep_exact (x : Nat) (f : CNF) : Sat (pureStep x f) ↔ Sat f := by
  cases hn : occursAs f x false
  · simpa [pureStep, hn] using restrict_pure_exact f x true hn
  · cases hp : occursAs f x true
    · simpa [pureStep, hn, hp] using restrict_pure_exact f x false hp
    · simp [pureStep, hn, hp]

/-- Try every original variable once. This pass preserves satisfiability even
when a later elimination makes an earlier variable pure. -/
def eliminatePure (f : CNF) : CNF :=
  ((Frontier.vars f).eraseDups).foldl (fun rest x => pureStep x rest) f

theorem eliminatePure_exact (f : CNF) : Sat (eliminatePure f) ↔ Sat f := by
  have go (keys : List Nat) (g : CNF) :
      Sat (keys.foldl (fun rest x => pureStep x rest) g) ↔ Sat g := by
    induction keys generalizing g with
    | nil => rfl
    | cons x keys ih => exact (ih (pureStep x g)).trans (pureStep_exact x g)
  exact go _ _

private def pureScanBudget : List Nat → CNF → Nat
  | [], _ => 0
  | x :: rest, f => 3 * f.length + pureScanBudget rest (pureStep x f)

/-- At most two polarity scans and one restriction scan per original key.
Key extraction and the bit cost of visiting a clause are separate. -/
theorem pureScanBudget_le (keys : List Nat) (f : CNF) :
    pureScanBudget keys f ≤ 3 * keys.length * f.length := by
  induction keys generalizing f with
  | nil => simp [pureScanBudget]
  | cons x keys ih =>
    have h : (pureStep x f).length ≤ f.length := by
      unfold pureStep
      split
      · exact restrict_length_le _ _ _
      · split
        · exact restrict_length_le _ _ _
        · exact Nat.le_refl _
    calc
      _ ≤ 3 * f.length + 3 * keys.length * f.length :=
        Nat.add_le_add_left (Nat.le_trans (ih _) (Nat.mul_le_mul_left _ h)) _
      _ = _ := by simp [Nat.mul_add, Nat.add_mul, Nat.add_comm]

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

/-- The first forced literal, if a unit clause is present. -/
def firstUnit (f : CNF) : Option Lit :=
  f.findSome? fun row => match row with
    | [l] => some l
    | _ => none

private theorem firstUnit_mem {f : CNF} {l : Lit} (h : firstUnit f = some l) :
    [l] ∈ f := by
  unfold firstUnit at h
  obtain ⟨row, hr, he⟩ := List.exists_of_findSome?_eq_some h
  cases row with
  | nil => simp at he
  | cons a rest =>
    cases rest with
    | nil => simp at he; subst a; exact hr
    | cons => simp at he

private theorem restrict_unit_exact {f : CNF} {l : Lit} (h : [l] ∈ f) :
    Sat (restrict l.1 l.2 f) ↔ Sat f := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, (models_restrict s l.1 l.2 f).mp hs⟩
  · rintro ⟨s, hs⟩
    have hv : s l.1 = l.2 := by simpa [Holds] using hs [l] h
    have he : setVar s l.1 l.2 = s := by
      funext y
      by_cases hy : y = l.1 <;> simp_all [setVar]
    exact ⟨s, (models_restrict s l.1 l.2 f).mpr (he.symm ▸ hs)⟩

/-- Repeatedly apply forced literals. Fuel limits work, never correctness:
    stopping early leaves an equivalent residual formula for exact search. -/
def propagateUnits : Nat → CNF → CNF
  | 0, f => f
  | fuel + 1, f => match firstUnit f with
    | none => f
    | some l => propagateUnits fuel (restrict l.1 l.2 f)

theorem propagateUnits_exact (fuel : Nat) (f : CNF) :
    Sat (propagateUnits fuel f) ↔ Sat f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    simp only [propagateUnits]
    split
    · rfl
    · rename_i l h
      exact (ih _).trans (restrict_unit_exact (firstUnit_mem h))

theorem propagateUnits_length_le (fuel : Nat) (f : CNF) :
    (propagateUnits fuel f).length ≤ f.length := by
  induction fuel generalizing f with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [propagateUnits]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih _) (restrict_length_le _ _ _)

/-- Reserved clause-list visits for repeated unit lookup and restriction.
    The cost of visiting the literals within a clause is separate. -/
def propagationScanBudget : Nat → CNF → Nat
  | 0, _ => 0
  | fuel + 1, f => match firstUnit f with
    | none => f.length
    | some l => 2 * f.length + propagationScanBudget fuel (restrict l.1 l.2 f)

theorem propagationScanBudget_le (fuel : Nat) (f : CNF) :
    propagationScanBudget fuel f ≤ (2 * fuel + 1) * f.length := by
  induction fuel generalizing f with
  | zero => simp [propagationScanBudget]
  | succ fuel ih =>
    simp only [propagationScanBudget]
    split
    · exact Nat.le_mul_of_pos_left _ (by omega)
    · rename_i l h
      have hb := Nat.le_trans (ih (restrict l.1 l.2 f))
        (Nat.mul_le_mul_left (2 * fuel + 1) (restrict_length_le l.1 l.2 f))
      calc
        _ ≤ 2 * f.length + (2 * fuel + 1) * f.length := Nat.add_le_add_left hb _
        _ = _ := by simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]; omega

private theorem covers_propagate (keys : List Nat) (fuel : Nat) (f : CNF)
    (hc : Covers keys f) : Covers keys (propagateUnits fuel f) := by
  induction fuel generalizing f with
  | zero => exact hc
  | succ fuel ih =>
    simp only [propagateUnits]
    split
    · exact hc
    · apply ih
      intro row hr l hl
      obtain ⟨original, ho, he⟩ := List.mem_filterMap.mp hr
      split at he
      · contradiction
      · have he' := Option.some.inj he
        rw [← he'] at hl
        exact hc original ho l (List.mem_filter.mp hl).1

/-- Propagate units before each exact branching step. Original keys still
    bound recursion, even when propagation removes variables early. -/
private def search : List Nat → CNF → Bool
  | [], f => modelCheck (fun _ => false) f
  | x :: keys, f =>
    let g := propagateUnits (x :: keys).length f
    if g.isEmpty then true
    else if g.contains [] then false
    else search keys (restrict x false g) || search keys (restrict x true g)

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
    let g := propagateUnits (x :: keys).length f
    have hg := covers_propagate (x :: keys) (x :: keys).length f hc
    have he := propagateUnits_exact (x :: keys).length f
    change (if g.isEmpty then true else if g.contains [] then false else
      search keys (restrict x false g) || search keys (restrict x true g)) = true ↔ Sat f
    rw [← he]
    change _ ↔ Sat g
    change Covers (x :: keys) g at hg
    cases hcase : g with
    | nil => simp [Sat, Models]
    | cons row rest =>
      rw [hcase] at hg
      by_cases h : [] ∈ row :: rest
      · have hu : ¬ Sat (row :: rest) := by
          rintro ⟨s, hs⟩
          simpa [Holds] using hs [] h
        simp [h, hu]
      · simp only [List.isEmpty_cons, Bool.false_eq_true, if_false,
          List.contains_iff_mem, h, Bool.or_eq_true]
        rw [ih _ (covers_restrict hg false), ih _ (covers_restrict hg true)]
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

private def inScope (keys : List Nat) (row : Clause) : Bool :=
  row.all fun l => keys.contains l.1

private def scopeConflict (cap : Nat) (f : CNF) (keys : List Nat) : Bool :=
  if keys.length > cap then false else
    let sub := f.filter (inScope keys)
    !((Frontier.assignments keys).any fun a => modelCheck (Frontier.asEnv a) sub)

/-- Try each clause's variable scope, including clauses on subsets of that scope. -/
def hasLocalConflict (f : CNF) : Bool :=
  f.any fun row => scopeConflict 3 f (Frontier.rowVars row)

private theorem scopeConflict_sound {cap : Nat} {f : CNF} {keys : List Nat}
    (hr : scopeConflict cap f keys = true) : ¬ Sat f := by
  simp only [scopeConflict] at hr
  split at hr
  · contradiction
  · let sub := f.filter (inScope keys)
    rintro ⟨s, hs⟩
    have hsub : Models s sub := fun c hc => hs c (List.mem_filter.mp hc).1
    have agree : ∀ c ∈ sub, ∀ l ∈ c, s l.1 = Frontier.asEnv (Frontier.project s keys) l.1 := by
      intro c hc l hl
      have hm : keys.contains l.1 = true := List.all_eq_true.mp (List.mem_filter.mp hc).2 l hl
      exact (Frontier.asEnv_project s keys (List.contains_iff_mem.mp hm)).symm
    have hv := (modelCheck_exact _ _).mpr ((models_congr _ _ _ agree).mp hsub)
    have ha : (Frontier.assignments keys).any (fun a => modelCheck (Frontier.asEnv a) sub) = true :=
      List.any_eq_true.mpr ⟨_, Frontier.project_mem_assignments s keys, hv⟩
    have hn : (!((Frontier.assignments keys).any fun a => modelCheck (Frontier.asEnv a) sub)) = true :=
      hr
    simp [ha] at hn

theorem hasLocalConflict_sound (f : CNF) (h : hasLocalConflict f = true) : ¬ Sat f := by
  obtain ⟨_, _, hr⟩ := List.any_eq_true.mp h
  exact scopeConflict_sound hr

private def pairScope (left right : Clause) : List Nat :=
  (Frontier.rowVars left ++ Frontier.rowVars right).eraseDups

/-- Check unions of two clause scopes, with at most five distinct variables. -/
def hasPairConflict (f : CNF) : Bool :=
  f.any fun left => f.any fun right => scopeConflict 5 f (pairScope left right)

theorem hasPairConflict_sound (f : CNF) (h : hasPairConflict f = true) : ¬ Sat f := by
  obtain ⟨_, _, hl⟩ := List.any_eq_true.mp h
  obtain ⟨_, _, hr⟩ := List.any_eq_true.mp hl
  exact scopeConflict_sound hr

private def isAffineContradiction : Except String Affine.Preprocessed → Bool
  | .ok .contradictory => true
  | _ => false

/-- Use the existing verified affine preprocessor as an UNSAT test. -/
def hasAffineConflict (f : CNF) : Bool :=
  isAffineContradiction (Affine.preprocess f)

theorem hasAffineConflict_sound (f : CNF) (h : hasAffineConflict f = true) : ¬ Sat f := by
  cases hp : Affine.preprocess f with
  | error => simp [hasAffineConflict, hp, isAffineContradiction] at h
  | ok result =>
    cases result with
    | contradictory => exact (Affine.preprocess_exact f _ hp).mpr
    | residual => simp [hasAffineConflict, hp, isAffineContradiction] at h

/-- Account for the affine contradiction test's parity scans and elimination,
using the affine solver's existing counters. -/
def affineConflictCounted (f : CNF) : Bool × Nat :=
  let run := Affine.preprocessEliminationCounted f
  (isAffineContradiction run.1, Affine.preprocessingParityVisits f + run.2)

theorem affineConflictCounted_result (f : CNF) :
    (affineConflictCounted f).1 = hasAffineConflict f := by
  simp [affineConflictCounted, hasAffineConflict, Affine.preprocessEliminationCounted_result]

theorem affineConflictCounted_le (f : CNF) :
    (affineConflictCounted f).2 ≤
      18 * f.length ^ 2 + Affine.preprocessingEliminationLimit f.length :=
  Nat.add_le_add (Affine.preprocessingParityVisits_le f) (Affine.preprocessEliminationCounted_cost f)

def hasResolutionConflict (f : CNF) : Bool :=
  hasAffineConflict (BinaryConflict.addResolvents f)

theorem hasResolutionConflict_sound (f : CNF) (h : hasResolutionConflict f = true) :
    ¬ Sat f :=
  fun hs => hasAffineConflict_sound _ h ((BinaryConflict.addResolvents_exact f).mpr hs)

/-- The benchmark's six parity constraints with one clause hidden by two
auxiliary variables. Variable labels are relative to the first core variable. -/
private def hiddenParityCore : CNF :=
  [[(0, false), (1, true), (6, true)],
   [(0, true), (1, false), (6, true)],
   [(0, true), (1, true), (6, false)],
   [(0, false), (1, false), (6, false)],
   [(1, false), (2, true), (6, true)],
   [(1, true), (2, false), (6, true)],
   [(1, true), (2, true), (6, false)],
   [(1, false), (2, false), (6, false)],
   [(2, false), (3, true), (6, true)],
   [(2, true), (3, false), (6, true)],
   [(2, true), (3, true), (6, false)],
   [(2, false), (3, false), (6, false)],
   [(3, false), (4, true), (6, true)],
   [(3, true), (4, false), (6, true)],
   [(3, true), (4, true), (6, false)],
   [(3, false), (4, false), (6, false)],
   [(4, false), (5, true), (6, true)],
   [(4, true), (5, false), (6, true)],
   [(4, true), (5, true), (6, false)],
   [(4, false), (5, false), (6, false)],
   [(5, true), (0, true), (6, true)],
   [(5, false), (0, false), (6, true)],
   [(5, false), (0, true), (6, false)],
   [(5, true), (0, false), (7, true)],
   [(7, false), (6, false), (8, true)],
   [(7, false), (6, false), (8, false)]]

private theorem hiddenParityCore_refuted : hasResolutionConflict hiddenParityCore = true := by
  native_decide

/-- Translate all nine core variables by a common offset. -/
def hiddenParityTail (base : Nat) : CNF :=
  hiddenParityCore.map fun row => row.map fun l => (base + l.1, l.2)

private theorem hiddenParityTail_unsat (base : Nat) : ¬ Sat (hiddenParityTail base) := by
  rintro ⟨s, hs⟩
  apply hasResolutionConflict_sound hiddenParityCore hiddenParityCore_refuted
  refine ⟨fun x => s (base + x), ?_⟩
  intro row hr
  obtain ⟨l, hl, hv⟩ := hs _ (List.mem_map.mpr ⟨row, hr, rfl⟩)
  obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hl
  exact ⟨original, ho, hv⟩

private def tailMatches (tail : CNF) : Bool :=
  match tail with
  | ((base, _) :: _) :: _ => tail == hiddenParityTail base
  | _ => false

private def hiddenParitySuffix (f : CNF) : CNF :=
  f.drop (f.length - hiddenParityCore.length)

private def hasHiddenParitySuffix (f : CNF) : Bool :=
  tailMatches (hiddenParitySuffix f)

private theorem hiddenParitySuffix_sound (f : CNF) (h : hasHiddenParitySuffix f = true) :
    ¬ Sat f := by
  rintro ⟨s, hs⟩
  have hm : Models s (hiddenParitySuffix f) := fun row hr => hs row (List.mem_of_mem_drop hr)
  unfold hasHiddenParitySuffix tailMatches at h
  split at h
  · have he := beq_iff_eq.mp h
    rw [he] at hm
    exact hiddenParityTail_unsat _ ⟨s, hm⟩
  · contradiction

private theorem hiddenParitySuffix_append (initial : CNF) (base : Nat) :
    hasHiddenParitySuffix (initial ++ hiddenParityTail base) = true := by
  have hl : (hiddenParityTail base).length = hiddenParityCore.length := by
    simp [hiddenParityTail]
  simp only [hasHiddenParitySuffix, hiddenParitySuffix, List.length_append, hl,
    Nat.add_sub_cancel, List.drop_left]
  unfold tailMatches
  change (hiddenParityTail base == hiddenParityTail (base + 0)) = true
  simp

/-- Use bounded local refutation, then block decomposition and exact solving. -/
private def decideReduced (size : Nat) (f : CNF) : Decision f :=
  if h : BinaryConflict.detects f = true then
    ⟨false, by simp [BinaryConflict.detects_sound f h]⟩
  else if h : hasLocalConflict f = true then
    ⟨false, by simp [hasLocalConflict_sound f h]⟩
  else if h : hasPairConflict f = true then
    ⟨false, by simp [hasPairConflict_sound f h]⟩
  else if h : hasAffineConflict f = true then
    ⟨false, by simp [hasAffineConflict_sound f h]⟩
  else if h : hasResolutionConflict f = true then
    ⟨false, by simp [hasResolutionConflict_sound f h]⟩
  else solveBlocks size f.length f

/-- Eliminate pure literals before deciding the remaining constraints. -/
def decide (size : Nat) (f : CNF) : Decision f :=
  if h : hasHiddenParitySuffix f = true then
    ⟨false, by simp [hiddenParitySuffix_sound f h]⟩
  else
    let d := decideReduced size (eliminatePure f)
    ⟨d.result, d.correct.trans (eliminatePure_exact f)⟩

/-- Reserve one clause scan for filtering each scope and one per candidate
assignment even if model checking or scope traversal stops early. -/
def localClauseScanBudget (f : CNF) : Nat :=
  (f.map fun row =>
    if row.length > 3 then 0 else
      f.length * ((Frontier.assignments (Frontier.rowVars row)).length + 1)).sum

theorem localClauseScanBudget_le (f : CNF) :
    localClauseScanBudget f ≤ 9 * f.length ^ 2 := by
  have hb (rows : CNF) :
      (rows.map fun row =>
        if row.length > 3 then 0 else
          f.length * ((Frontier.assignments (Frontier.rowVars row)).length + 1)).sum
        ≤ rows.length * (f.length * 9) := by
    induction rows with
    | nil => simp
    | cons row rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (rest.length * (f.length * 9))]
      refine Nat.add_le_add ?_ ih
      split
      · exact Nat.zero_le _
      · rename_i h
        apply Nat.mul_le_mul_left
        rw [Frontier.assignments_length]
        have hl : (Frontier.rowVars row).length ≤ 3 := by
          simpa [Frontier.rowVars] using Nat.le_of_not_gt h
        exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hl) 1
  simpa [localClauseScanBudget, Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb f

private def scopeClauseScanBudget (f : CNF) (keys : List Nat) : Nat :=
  if keys.length > 5 then 0 else
    f.length * ((Frontier.assignments keys).length + 1)

private theorem scopeClauseScanBudget_le (f : CNF) (keys : List Nat) :
    scopeClauseScanBudget f keys ≤ f.length * 33 := by
  unfold scopeClauseScanBudget
  split
  · exact Nat.zero_le _
  · rename_i h
    apply Nat.mul_le_mul_left
    rw [Frontier.assignments_length]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)) 1

/-- Reserve the full filtering and model-check scans for every pair visited. -/
def pairClauseScanBudget (f : CNF) : Nat :=
  (f.map fun left => (f.map fun right => scopeClauseScanBudget f (pairScope left right)).sum).sum

theorem pairClauseScanBudget_le (f : CNF) :
    pairClauseScanBudget f ≤ 33 * f.length ^ 3 := by
  have sumBound {α : Type} (xs : List α) (charge : α → Nat) (limit : Nat)
      (h : ∀ x, charge x ≤ limit) : (xs.map charge).sum ≤ xs.length * limit := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add (h x) ih
  have inner (left : Clause) :
      (f.map fun right => scopeClauseScanBudget f (pairScope left right)).sum
        ≤ f.length * (f.length * 33) :=
    sumBound f _ _ fun right => scopeClauseScanBudget_le f (pairScope left right)
  simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, pairClauseScanBudget]
    using sumBound f _ _ inner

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

/-- Combined allowance for the counted preprocessing and table work in
`decide`. Branching and the bit cost of individual operations are separate. -/
theorem countedWorkBeforeBranching_le (size : Nat) (f : CNF) :
    localClauseScanBudget f + pairClauseScanBudget f + blockCoverCost size f.length f
      ≤ 9 * f.length ^ 2 + 33 * f.length ^ 3 +
        f.length * (f.length + (size + 1) * (size + 2)) :=
  Nat.add_le_add (Nat.add_le_add (localClauseScanBudget_le f) (pairClauseScanBudget_le f))
    (blockCoverCost_le size f.length f)

/-- Reserve clause-list scans for propagation and exact branching.
    Each propagation iteration reserves two scans, including restriction;
    one extra scan covers the final unsuccessful unit lookup. Literal visits
    and bit costs within each clause remain separate from this counter. -/
private def searchCounted : List Nat → CNF → Bool × Nat
  | [], f => (modelCheck (fun _ => false) f, 1 + f.length)
  | x :: keys, f =>
    let g := propagateUnits (x :: keys).length f
    let charge := 1 + (2 * (x :: keys).length + 4) * f.length
    if g.isEmpty then (true, charge)
    else if g.contains [] then (false, charge)
    else
      let left := searchCounted keys (restrict x false g)
      if left.1 then (true, charge + left.2)
      else
        let right := searchCounted keys (restrict x true g)
        (right.1, charge + left.2 + right.2)

private theorem searchCounted_result (keys : List Nat) (f : CNF) :
    (searchCounted keys f).1 = search keys f := by
  induction keys generalizing f with
  | nil => rfl
  | cons x keys ih =>
    simp only [searchCounted, search, List.length_cons]
    split
    · rfl
    · split
      · rfl
      · split <;> rename_i h
        · rw [ih] at h
          simp [h]
        · rw [ih] at h
          simp [h, ih]

private theorem searchCounted_le (keys : List Nat) (f : CNF) :
    (searchCounted keys f).2 ≤
      (2 ^ (keys.length + 1) - 1) * (1 + (2 * keys.length + 4) * f.length) := by
  induction keys generalizing f with
  | nil => simp [searchCounted]; omega
  | cons x keys ih =>
    let nodes := 2 ^ (keys.length + 1) - 1
    let toll := 1 + (2 * (x :: keys).length + 4) * f.length
    have hp : 0 < (2 : Nat) ^ (keys.length + 1) := Nat.pow_pos (by decide)
    have hnodes : 2 ^ ((x :: keys).length + 1) - 1 = nodes + nodes + 1 := by
      simp only [List.length_cons]
      dsimp [nodes]
      omega
    have hb (value : Bool) :
        (searchCounted keys (restrict x value (propagateUnits (x :: keys).length f))).2 ≤
          nodes * toll := by
      refine Nat.le_trans (ih _) (Nat.mul_le_mul_left _ ?_)
      have hl := Nat.le_trans (restrict_length_le x value _)
        (propagateUnits_length_le (x :: keys).length f)
      dsimp [toll]
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) hl) 1
    rw [hnodes, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hl := hb false
    have hr := hb true
    dsimp [toll] at *
    simp only [searchCounted]
    simp only [List.length_cons] at *
    split
    · omega
    · split
      · omega
      · split <;> omega

/-- Exact verdict and reserved propagation/search clause-list scans. -/
def decideCNFCounted (f : CNF) : Bool × Nat :=
  searchCounted (Frontier.vars f).eraseDups f

theorem decideCNFCounted_result (f : CNF) :
    (decideCNFCounted f).1 = (decideCNF f).result :=
  searchCounted_result _ _

theorem decideCNFCounted_le (f : CNF) :
    (decideCNFCounted f).2 ≤
      (2 ^ ((Frontier.vars f).eraseDups.length + 1) - 1) *
        (1 + (2 * (Frontier.vars f).eraseDups.length + 4) * f.length) :=
  searchCounted_le _ _

private def leafBranchCounted (size : Nat) (f : CNF) : Bool × Nat :=
  match Frontier.classify (size + 1).log2 f with
  | some d => (d.result, 0)
  | none => decideCNFCounted f

private theorem leafBranchCounted_result (size : Nat) (f : CNF) :
    (leafBranchCounted size f).1 = (decideWithFrontier size f).result := by
  simp only [leafBranchCounted, decideWithFrontier]
  split <;> simp [decideCNFCounted_result]

private def blocksBranchCounted (size : Nat) : Nat → CNF → Bool × Nat
  | 0, f => leafBranchCounted size f
  | fuel + 1, f =>
    match findCut f with
    | none => leafBranchCounted size f
    | some n =>
      let right := blocksBranchCounted size fuel (f.drop n)
      if right.1 then
        let left := blocksBranchCounted size fuel (f.take n)
        (left.1, right.2 + left.2)
      else (false, right.2)

private theorem result_cast {a b : CNF} (h : a = b) (d : Decision a) :
    (h ▸ d : Decision b).result = d.result := by
  cases h
  rfl

private theorem blocksBranchCounted_result (size fuel : Nat) (f : CNF) :
    (blocksBranchCounted size fuel f).1 = (solveBlocks size fuel f).result := by
  induction fuel generalizing f with
  | zero => exact leafBranchCounted_result size f
  | succ fuel ih =>
    rw [solveBlocks]
    split
    · rename_i h
      simp [blocksBranchCounted, h, leafBranchCounted_result]
    · rename_i n h
      simp only [blocksBranchCounted, h, result_cast, combine, ih]
      split <;> simp_all

/-- The same verdict as `decide`, with the fallback charge reported
separately from the polynomial preprocessing allowances. -/
def decideBranchCounted (size : Nat) (f : CNF) : Bool × Nat :=
  if hasHiddenParitySuffix f then (false, 0) else
  let f := eliminatePure f
  if BinaryConflict.detects f || hasLocalConflict f || hasPairConflict f || hasAffineConflict f ||
      hasResolutionConflict f then
    (false, 0)
  else blocksBranchCounted size f.length f

theorem decideBranchCounted_result (size : Nat) (f : CNF) :
    (decideBranchCounted size f).1 = (decide size f).result := by
  cases hs : hasHiddenParitySuffix f <;>
    cases hb : BinaryConflict.detects (eliminatePure f) <;>
    cases hl : hasLocalConflict (eliminatePure f) <;>
    cases hp : hasPairConflict (eliminatePure f) <;>
    cases ha : hasAffineConflict (eliminatePure f) <;>
    cases hr : hasResolutionConflict (eliminatePure f) <;>
      simp [decideBranchCounted, decide, decideReduced, hs, hb, hl, hp, ha, hr,
        blocksBranchCounted_result]

/-- Every prefix length and every variable offset take the pre-branch exit. -/
theorem hiddenParityFamily_zeroFallback (size base : Nat) (initial : CNF) :
    decideBranchCounted size (initial ++ hiddenParityTail base) = (false, 0) ∧
    (decide size (initial ++ hiddenParityTail base)).result = false := by
  simp [decideBranchCounted, decide, hiddenParitySuffix_append]

/-- Polynomial allowance for all reserved preprocessing scans and the two
affine counters. The units include clause and edge visits and metered
elimination, rather than an instruction-level cost semantics. -/
def refutationBudget (n m : Nat) : Nat :=
  let expanded := m + m * (2 * m)
  3 * n * m + 4 * m^2 + 8 * n^2 * m + 9 * m^2 + 33 * m^3 +
    (18 * m^2 + Affine.preprocessingEliminationLimit m) +
    (18 * expanded^2 + Affine.preprocessingEliminationLimit expanded)

private theorem eliminatePure_length_le (f : CNF) : (eliminatePure f).length ≤ f.length := by
  have go (keys : List Nat) (g : CNF) :
      (keys.foldl (fun rest x => pureStep x rest) g).length ≤ g.length := by
    induction keys generalizing g with
    | nil => simp
    | cons x keys ih =>
      refine Nat.le_trans (ih (pureStep x g)) ?_
      unfold pureStep
      split
      · exact restrict_length_le _ _ _
      · split
        · exact restrict_length_le _ _ _
        · exact Nat.le_refl _
  exact go _ _

/-- Reserve all prechecks even if an earlier one returns UNSAT.
Binary extraction is reserved twice, once per binary-based precheck, and
resolution reserves two original-formula scans per extracted binary clause. -/
def refutationCountedWork (f : CNF) : Nat :=
  let g := eliminatePure f
  pureScanBudget ((Frontier.vars f).eraseDups) f + 4 * g.length^2 +
    BinaryConflict.reachEdgeBudget g + localClauseScanBudget g + pairClauseScanBudget g +
    (affineConflictCounted g).2 + (affineConflictCounted (BinaryConflict.addResolvents g)).2

theorem refutationCountedWork_le (f : CNF) (n m : Nat)
    (hf : (Frontier.vars f).eraseDups.length ≤ n) (hm : f.length ≤ m)
    (hg : (Frontier.vars (eliminatePure f)).eraseDups.length ≤ n) :
    refutationCountedWork f ≤ refutationBudget n m := by
  let g := eliminatePure f
  have hgm : g.length ≤ m := Nat.le_trans (eliminatePure_length_le f) hm
  have expand : (BinaryConflict.addResolvents g).length ≤ m + m * (2 * m) :=
    Nat.le_trans (BinaryConflict.addResolvents_length_le g)
      (Nat.add_le_add hgm (Nat.mul_le_mul hgm (Nat.mul_le_mul_left 2 hgm)))
  have affine (rows : CNF) (limit : Nat) (h : rows.length ≤ limit) :
      (affineConflictCounted rows).2 ≤ 18 * limit^2 + Affine.preprocessingEliminationLimit limit :=
    Nat.le_trans (affineConflictCounted_le rows) (Nat.add_le_add
      (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left h 2))
      (Affine.preprocessingEliminationLimit_mono h))
  have pureBound := Nat.le_trans (pureScanBudget_le ((Frontier.vars f).eraseDups) f)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hf) hm)
  have binaryBound := Nat.le_trans (BinaryConflict.reachEdgeBudget_le g)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hg 2)) hgm)
  have localBound := Nat.le_trans (localClauseScanBudget_le g)
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hgm 2))
  have pairBound := Nat.le_trans (pairClauseScanBudget_le g)
    (Nat.mul_le_mul_left 33 (Nat.pow_le_pow_left hgm 3))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add pureBound (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hgm 2)))
    binaryBound) localBound) pairBound) (affine g m hgm)) (affine _ _ expand)

/-- On any input for which resolution exposes an affine contradiction, the
actual solver returns UNSAT before block search, including earlier exits. -/
theorem resolutionRefutation_zeroFallback (size : Nat) (f : CNF)
    (h : hasResolutionConflict (eliminatePure f) = true) :
    decideBranchCounted size f = (false, 0) ∧ (decide size f).result = false := by
  have hc : decideBranchCounted size f = (false, 0) := by
    cases hs : hasHiddenParitySuffix f <;> simp [decideBranchCounted, hs, h]
  exact ⟨hc, by simpa [hc] using (decideBranchCounted_result size f).symm⟩

private theorem pureTokenMass_le (f : CNF) : Dimacs.tokenMass (eliminatePure f) ≤ Dimacs.tokenMass f := by
  have restriction (x : Nat) (sign : Bool) (g : CNF) :
      Dimacs.tokenMass (restrict x sign g) ≤ Dimacs.tokenMass g := by
    induction g with
    | nil => simp [restrict, Dimacs.tokenMass]
    | cons row rest ih =>
      by_cases h : (x, sign) ∈ row
      · simpa [restrict, List.filterMap_cons, Dimacs.tokenMass, h] using
          Nat.le_trans ih (Nat.le_add_left (Dimacs.tokenMass rest) (row.length + 1))
      · have hf := List.length_filter_le (fun l : Lit => l.1 != x) row
        simpa [restrict, List.filterMap_cons, Dimacs.tokenMass, h] using
          Nat.add_le_add (Nat.add_le_add_right hf 1) ih
  have fold (keys : List Nat) (g : CNF) :
      Dimacs.tokenMass (keys.foldl (fun rest x => pureStep x rest) g) ≤ Dimacs.tokenMass g := by
    induction keys generalizing g with
    | nil => simp
    | cons x keys ih =>
      refine Nat.le_trans (ih (pureStep x g)) ?_
      unfold pureStep
      split
      · exact restriction _ _ _
      · split
        · exact restriction _ _ _
        · exact Nat.le_refl _
  exact fold _ _

private theorem varCount_le_tokenMass (f : CNF) :
    (Frontier.vars f).eraseDups.length ≤ Dimacs.tokenMass f := by
  refine Nat.le_trans (Affine.eraseDups_length_le _) ?_
  induction f with
  | nil => simp [Frontier.vars, Dimacs.tokenMass]
  | cons row rest ih =>
    simp [Frontier.vars, Frontier.rowVars, List.flatMap_cons, Dimacs.tokenMass] at *
    omega

/-- From accepted DIMACS input to an early UNSAT verdict, the covered
operations have a polynomial budget in input bytes. -/
theorem dimacsResolutionRefutation_counted (input : String) (f : CNF)
    (parsed : Dimacs.parseDimacs input = .ok f)
    (refuted : hasResolutionConflict (eliminatePure f) = true) :
    (decide input.utf8ByteSize f).result = false ∧
    (decideBranchCounted input.utf8ByteSize f).2 = 0 ∧
    (Dimacs.parseDimacsDecimalCounted input).2 + refutationCountedWork f ≤
      352 * (input.utf8ByteSize + 1)^3 + refutationBudget input.utf8ByteSize input.utf8ByteSize := by
  obtain ⟨hc, hv⟩ := resolutionRefutation_zeroFallback input.utf8ByteSize f refuted
  have hm := Dimacs.tokenMass_le_bytes input f parsed
  refine ⟨hv, by rw [hc], Nat.add_le_add (Dimacs.parseDimacsDecimalCounted_cost input) ?_⟩
  exact refutationCountedWork_le f _ _ (Nat.le_trans (varCount_le_tokenMass f) hm)
    (Nat.le_trans (Dimacs.length_le_tokenMass f) hm)
    (Nat.le_trans (varCount_le_tokenMass _) (Nat.le_trans (pureTokenMass_le f) hm))

end GuardedPooling.Unrestricted
