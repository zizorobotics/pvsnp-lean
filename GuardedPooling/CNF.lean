import Std

/-! Boolean clause semantics and proof-carrying SAT/UNSAT decisions. -/
namespace GuardedPooling

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Env := Nat → Bool

def Holds (s : Env) (c : Clause) : Prop := ∃ l ∈ c, s l.1 = l.2
def Models (s : Env) (f : CNF) : Prop := ∀ c ∈ f, Holds s c
def Sat (f : CNF) : Prop := ∃ s, Models s f

structure Decision (f : CNF) where
  result : Bool
  correct : result = true ↔ Sat f

def modelCheck (s : Env) (f : CNF) : Bool :=
  f.all fun c => c.any fun l => decide (s l.1 = l.2)

theorem modelCheck_exact (s : Env) (f : CNF) : modelCheck s f = true ↔ Models s f := by
  simp [modelCheck, Models, Holds, List.all_eq_true, List.any_eq_true]

theorem holds_cons (s : Env) (l : Lit) (t : Clause) :
    Holds s (l :: t) ↔ s l.1 = l.2 ∨ Holds s t := by
  constructor
  · rintro ⟨k, hk, hv⟩
    rcases List.mem_cons.mp hk with h | h
    · exact Or.inl (h ▸ hv)
    · exact Or.inr ⟨k, h, hv⟩
  · rintro (h | ⟨k, hk, hv⟩)
    · exact ⟨l, by simp, h⟩
    · exact ⟨k, List.mem_cons_of_mem _ hk, hv⟩

theorem models_append (s : Env) (a b : CNF) : Models s (a ++ b) ↔ Models s a ∧ Models s b := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
      fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩
  · rintro ⟨ha, hb⟩ c hc
    rcases List.mem_append.mp hc with h | h
    · exact ha c h
    · exact hb c h

theorem pad_exact (s : Env) (x : Nat) (tail : Clause) :
    Models s [[(x, true)] ++ tail, [(x, false)] ++ tail] ↔ Holds s tail := by
  constructor
  · intro h
    have ht := (holds_cons s (x, true) tail).mp (h _ (by simp))
    have hf := (holds_cons s (x, false) tail).mp (h _ (by simp))
    cases e : s x <;> simp_all
  · intro h c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (holds_cons s _ _).mpr (Or.inr h)
    · exact (holds_cons s _ _).mpr (Or.inr h)

theorem models_congr (s t : Env) (f : CNF)
    (h : ∀ c ∈ f, ∀ l ∈ c, s l.1 = t l.1) : Models s f ↔ Models t f := by
  constructor
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, (h c hc l hl).symm.trans hv⟩
  · intro ht c hc
    obtain ⟨l, hl, hv⟩ := ht c hc
    exact ⟨l, hl, (h c hc l hl).trans hv⟩

theorem interval_product (a b : CNF) (cut : Nat)
    (ha : ∀ c ∈ a, ∀ l ∈ c, l.1 < cut)
    (hb : ∀ c ∈ b, ∀ l ∈ c, cut ≤ l.1) : Sat (a ++ b) ↔ Sat a ∧ Sat b := by
  constructor
  · rintro ⟨s, hs⟩
    have hm := (models_append s a b).mp hs
    exact ⟨⟨s, hm.1⟩, ⟨s, hm.2⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    let u : Env := fun x => if x < cut then s x else t x
    have hua : ∀ c ∈ a, ∀ l ∈ c, s l.1 = u l.1 := by
      intro c hc l hl
      simp [u, ha c hc l hl]
    have hub : ∀ c ∈ b, ∀ l ∈ c, t l.1 = u l.1 := by
      intro c hc l hl
      simp [u, Nat.not_lt_of_ge (hb c hc l hl)]
    exact ⟨u, (models_append u a b).mpr
      ⟨(models_congr s u a hua).mp hs, (models_congr t u b hub).mp ht⟩⟩

end GuardedPooling
