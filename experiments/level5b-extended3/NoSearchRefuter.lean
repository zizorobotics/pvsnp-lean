import GuardedPooling.BinaryConflict
import GuardedPooling.BitComplexity

/-! Bounded refutation prechecks with no recursive SAT search. -/
namespace GuardedPooling.NoSearchRefuter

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


def refutes (f : CNF) : Bool :=
  let g := eliminatePure f
  BinaryConflict.detects g || hasLocalConflict g || hasPairConflict g ||
    hasAffineConflict g || hasResolutionConflict g

theorem refutes_sound (f : CNF) (h : refutes f = true) : ¬ Sat f := by
  intro hs
  have hg := (eliminatePure_exact f).mpr hs
  simp only [refutes, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact BinaryConflict.detects_sound _ h hg
  · exact hasLocalConflict_sound _ h hg
  · exact hasPairConflict_sound _ h hg
  · exact hasAffineConflict_sound _ h hg
  · exact hasResolutionConflict_sound _ h hg

end GuardedPooling.NoSearchRefuter
