import GuardedPooling.CNF

namespace GuardedPooling.Affine

abbrev Word := Nat
abbrev Form := Word × Bool
abbrev Formula := List (List Form)
abbrev Equation := Word × Bool

def coordinate (i : Nat) : Word := 1 <<< i

def dot (n : Nat) (s : Env) (w : Word) : Bool :=
  match n with
  | 0 => false
  | n + 1 => xor (dot n s w) (w.testBit n && s n)

theorem dot_xor (n : Nat) (s : Env) (x y : Word) :
    dot n s (x ^^^ y) = xor (dot n s x) (dot n s y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, Nat.testBit_xor, ih]
    cases dot n s x <;> cases dot n s y <;> cases x.testBit n <;>
      cases y.testBit n <;> cases s n <;> rfl

def Satisfies (n : Nat) (s : Env) (e : Equation) : Prop := dot n s e.1 = e.2

def addEquation (a b : Equation) : Equation := (a.1 ^^^ b.1, xor a.2 b.2)

theorem row_add_exact (n : Nat) (s : Env) (a b : Equation) :
    (Satisfies n s a ∧ Satisfies n s b) ↔
      (Satisfies n s a ∧ Satisfies n s (addEquation b a)) := by
  simp only [Satisfies, addEquation, dot_xor]
  by_cases ha : dot n s a.1 = a.2
  · rw [ha]
    cases a.2 <;> cases b.2 <;> cases dot n s b.1 <;> decide
  · simp [ha]

/-! Echelon pivots ordered by decreasing binary significance. Tags are
    either affine right-hand sides, basis coordinates, or ambient vectors. -/
structure Row where
  vector : Word
  tag : Word
  deriving Repr

@[ext] theorem Row.ext_eq (a b : Row) (hv : a.vector = b.vector) (ht : a.tag = b.tag) : a = b := by
  cases a
  cases b
  simp_all

abbrev Basis := List (Nat × Row)

inductive InSpan (words : List Word) : Word → Prop where
  | zero : InSpan words 0
  | generator {w} : w ∈ words → InSpan words w
  | add {x y} : InSpan words x → InSpan words y → InSpan words (x ^^^ y)

theorem InSpan.mono {a b : List Word} {w : Word}
    (h : InSpan a w) (incl : ∀ v ∈ a, v ∈ b) : InSpan b w := by
  induction h with
  | zero => exact .zero
  | generator hv => exact .generator (incl _ hv)
  | add _ _ ha hb => exact .add ha hb

theorem InSpan.subst {a b : List Word} {w : Word}
    (h : InSpan a w) (generates : ∀ v ∈ a, InSpan b v) : InSpan b w := by
  induction h with
  | zero => exact .zero
  | generator hv => exact generates _ hv
  | add _ _ ha hb => exact .add ha hb

def vectors (basis : Basis) : List Word := basis.map (fun p => p.2.vector)

def rowXor (a b : Row) : Row := ⟨a.vector ^^^ b.vector, a.tag ^^^ b.tag⟩

def reduceStep (r : Row) (p : Nat × Row) : Row :=
  if r.vector.testBit p.1 then rowXor r p.2 else r

theorem rowXor_comm (a b : Row) : rowXor a b = rowXor b a := by
  ext <;> simp [rowXor, Nat.xor_comm]

theorem rowXor_assoc (a b c : Row) : rowXor (rowXor a b) c = rowXor a (rowXor b c) := by
  ext <;> simp [rowXor, Nat.xor_assoc]

@[simp] theorem rowXor_self (a : Row) : rowXor a a = ⟨0, 0⟩ := by
  ext <;> simp [rowXor]

@[simp] theorem rowXor_zero (a : Row) : rowXor a ⟨0, 0⟩ = a := by
  ext <;> simp [rowXor]

@[simp] theorem zero_rowXor (a : Row) : rowXor ⟨0, 0⟩ a = a := by
  rw [rowXor_comm, rowXor_zero]

def reduce (basis : Basis) (input : Row) : Row :=
  basis.foldl reduceStep input

theorem reduce_linear (basis : Basis) (a b : Row) :
    reduce basis (rowXor a b) = rowXor (reduce basis a) (reduce basis b) := by
  induction basis generalizing a b with
  | nil => rfl
  | cons p basis ih =>
    obtain ⟨i, r⟩ := p
    change reduce basis (if (rowXor a b).vector.testBit i then rowXor (rowXor a b) r else rowXor a b)
      = rowXor (reduce basis (if a.vector.testBit i then rowXor a r else a))
        (reduce basis (if b.vector.testBit i then rowXor b r else b))
    have comm1 : rowXor (rowXor a r) b = rowXor (rowXor a b) r := by
      rw [rowXor_assoc, rowXor_comm r b, ← rowXor_assoc]
    have comm2 : rowXor (rowXor a r) (rowXor b r) = rowXor a b := by
      rw [← rowXor_assoc (rowXor a r) b r, comm1, rowXor_assoc, rowXor_self, rowXor_zero]
    have hbit : (rowXor a b).vector.testBit i = xor (a.vector.testBit i) (b.vector.testBit i) :=
      Nat.testBit_xor ..
    cases ha : a.vector.testBit i <;> cases hb : b.vector.testBit i <;>
      simp only [hbit, ha, hb, Bool.false_xor, Bool.true_xor, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, if_false, if_true] <;>
      first | exact ih a b | rw [← ih, comm1] | rw [← ih, comm2] |
        rw [← ih, rowXor_assoc]

@[simp] theorem reduce_zero_vector (basis : Basis) (tag : Word) :
    reduce basis ⟨0, tag⟩ = ⟨0, tag⟩ := by
  induction basis with
  | nil => rfl
  | cons p basis ih =>
    obtain ⟨i, r⟩ := p
    change reduce basis (if (0 : Nat).testBit i then _ else ⟨0, tag⟩) = _
    simpa using ih

theorem reduce_closed (basis : Basis) (input : Row) (P : Row → Prop)
    (hx : ∀ a b, P a → P b → P (rowXor a b))
    (hb : ∀ p ∈ basis, P p.2) (hi : P input) : P (reduce basis input) := by
  induction basis generalizing input with
  | nil => exact hi
  | cons p basis ih =>
    obtain ⟨i, row⟩ := p
    change P (reduce basis (if input.vector.testBit i then rowXor input row else input))
    apply ih _ (fun p hm => hb p (List.mem_cons_of_mem _ hm))
    split
    · exact hx _ _ hi (hb (i, row) (by simp))
    · exact hi

theorem reduce_difference_span (basis : Basis) (input : Row) :
    InSpan (vectors basis) (input.vector ^^^ (reduce basis input).vector) := by
  induction basis generalizing input with
  | nil => simpa [reduce] using (InSpan.zero (words := vectors []))
  | cons p basis ih =>
    obtain ⟨i, row⟩ := p
    change InSpan (row.vector :: vectors basis)
      (input.vector ^^^ (reduce basis (if input.vector.testBit i then _ else input)).vector)
    split
    · let v : Row := ⟨input.vector ^^^ row.vector, input.tag ^^^ row.tag⟩
      have hx := (ih v).mono (b := row.vector :: vectors basis)
        (fun _ h => List.mem_cons_of_mem _ h)
      have hr : InSpan (row.vector :: vectors basis) row.vector := .generator (by simp)
      have h := InSpan.add hr hx
      have cancel : row.vector ^^^ (input.vector ^^^ row.vector) = input.vector := by
        rw [Nat.xor_comm input.vector row.vector, ← Nat.xor_assoc]
        simp
      simpa [v, rowXor, ← Nat.xor_assoc, cancel] using h
    · exact (ih input).mono (fun _ h => List.mem_cons_of_mem _ h)

theorem reduced_zero_in_span (basis : Basis) (w : Word)
    (h : (reduce basis ⟨w, 0⟩).vector = 0) : InSpan (vectors basis) w := by
  simpa [h] using reduce_difference_span basis ⟨w, 0⟩

theorem dot_zero (n : Nat) (s : Env) : dot n s 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, ih]

def discrepancy (readVector readTag : Word → Bool) (r : Row) : Bool :=
  xor (readVector r.vector) (readTag r.tag)

theorem reduce_preserves_tag
    (basis : Basis) (input : Row) (n k : Nat) (s t : Env)
    (h : ∀ p ∈ basis, dot n s p.2.vector = dot k t p.2.tag) :
    discrepancy (dot n s) (dot k t) (reduce basis input) =
      discrepancy (dot n s) (dot k t) input := by
  induction basis generalizing input with
  | nil => rfl
  | cons p basis ih =>
    obtain ⟨i, row⟩ := p
    have hp := h (i, row) (by simp)
    have ht : ∀ p ∈ basis, dot n s p.2.vector = dot k t p.2.tag :=
      fun p hm => h p (List.mem_cons_of_mem _ hm)
    change discrepancy _ _ (reduce basis (if input.vector.testBit i then _ else input)) = _
    rw [ih _ ht]
    split
    · simp only [discrepancy, rowXor, dot_xor, hp]
      cases dot n s input.vector <;> cases dot k t input.tag <;>
        cases dot k t row.tag <;> rfl
    · rfl

def placePivot (p : Nat × Row) : Basis → Basis
  | [] => [p]
  | q :: qs => if q.1 < p.1 then p :: q :: qs else q :: placePivot p qs

theorem mem_placePivot (p x : Nat × Row) (basis : Basis) :
    x ∈ placePivot p basis ↔ x = p ∨ x ∈ basis := by
  induction basis with
  | nil => simp [placePivot]
  | cons q qs ih =>
    by_cases h : q.1 < p.1 <;> simp [placePivot, h, ih, or_left_comm]

def Echelon (basis : Basis) : Prop :=
  basis.Pairwise (fun a b => b.1 < a.1) ∧
    ∀ p ∈ basis, p.2.vector ≠ 0 ∧ p.2.vector.log2 = p.1

theorem Echelon.tail {p : Nat × Row} {basis : Basis} (h : Echelon (p :: basis)) :
    Echelon basis :=
  ⟨(List.pairwise_cons.mp h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem Echelon.high_zero {basis : Basis} (h : Echelon basis) {p : Nat × Row}
    (hp : p ∈ basis) {i : Nat} (hi : p.1 < i) : p.2.vector.testBit i = false := by
  obtain ⟨hn, hl⟩ := h.2 p hp
  exact Nat.testBit_lt_two_pow ((Nat.log2_lt hn).mp (hl ▸ hi))

theorem Echelon.pivot_set {basis : Basis} (h : Echelon basis) {p : Nat × Row}
    (hp : p ∈ basis) : p.2.vector.testBit p.1 = true := by
  obtain ⟨hn, hl⟩ := h.2 p hp
  rw [← hl]
  exact Nat.testBit_log2 hn

theorem reduce_basis_row (basis : Basis) (h : Echelon basis) {p : Nat × Row}
    (hp : p ∈ basis) : reduce basis p.2 = ⟨0, 0⟩ := by
  induction basis with
  | nil => simp at hp
  | cons q basis ih =>
    change reduce basis (if p.2.vector.testBit q.1 then rowXor p.2 q.2 else p.2) = _
    rcases List.mem_cons.mp hp with rfl | hp
    · have he := h.pivot_set (p := p) (by simp)
      simp [he]
    · have he := h.tail.high_zero hp ((List.pairwise_cons.mp h.1).1 _ hp)
      simpa [he] using ih h.tail hp

theorem reduce_preserves_clear (basis : Basis) (r : Row) (i : Nat)
    (hb : ∀ p ∈ basis, p.2.vector.testBit i = false)
    (hr : r.vector.testBit i = false) : (reduce basis r).vector.testBit i = false :=
  reduce_closed basis r (fun x => x.vector.testBit i = false)
    (fun a b ha hb => by simp [rowXor, Nat.testBit_xor, ha, hb]) hb hr

theorem reduce_clears_pivot (basis : Basis) (r : Row) (h : Echelon basis)
    {p : Nat × Row} (hp : p ∈ basis) : (reduce basis r).vector.testBit p.1 = false := by
  induction basis generalizing r with
  | nil => simp at hp
  | cons q basis ih =>
    change (reduce basis (if r.vector.testBit q.1 then rowXor r q.2 else r)).vector.testBit p.1 = false
    rcases List.mem_cons.mp hp with rfl | hp
    · apply reduce_preserves_clear
      · intro a ha
        exact h.tail.high_zero ha ((List.pairwise_cons.mp h.1).1 a ha)
      · have hq := h.pivot_set (p := p) (by simp)
        cases hr : r.vector.testBit p.1 <;> simp [hr, rowXor, Nat.testBit_xor, hq]
    · exact ih _ h.tail hp

theorem Echelon.place {basis : Basis} (h : Echelon basis) (p : Nat × Row)
    (hn : p.2.vector ≠ 0) (hl : p.2.vector.log2 = p.1)
    (fresh : ∀ q ∈ basis, q.1 ≠ p.1) : Echelon (placePivot p basis) := by
  constructor
  · induction basis with
    | nil => simp [placePivot]
    | cons q qs ih =>
      by_cases hq : q.1 < p.1
      · simp only [placePivot, hq, if_true, List.pairwise_cons]
        exact ⟨fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hq
          · exact Nat.lt_trans ((List.pairwise_cons.mp h.1).1 _ ha) hq,
          (List.pairwise_cons.mp h.1).1, (List.pairwise_cons.mp h.1).2⟩
      · simp only [placePivot, hq, if_false, List.pairwise_cons]
        exact ⟨fun a ha => by
          rcases (mem_placePivot _ _ _).mp ha with rfl | ha
          · have hne := fresh q (by simp)
            omega
          · exact (List.pairwise_cons.mp h.1).1 _ ha,
          ih h.tail (fun a ha => fresh a (List.mem_cons_of_mem _ ha))⟩
  · intro q hq
    rcases (mem_placePivot _ _ _).mp hq with rfl | hq
    · exact ⟨hn, hl⟩
    · exact h.2 q hq

def insert (basis : Basis) (input : Row) : Basis × Row :=
  let r := reduce basis input
  if r.vector == 0 then (basis, r)
  else
    let i := r.vector.log2
    (placePivot (i, r) basis, r)

theorem Echelon.insert {basis : Basis} (h : Echelon basis) (r : Row) :
    Echelon (insert basis r).1 := by
  by_cases hn : (reduce basis r).vector = 0
  · simpa [Affine.insert, hn] using h
  · simp only [Affine.insert, beq_iff_eq, hn, if_false]
    apply h.place _ hn rfl
    intro p hp he
    have hc := reduce_clears_pivot basis r h hp
    rw [he, Nat.testBit_log2 hn] at hc
    contradiction

theorem insert_closed (basis : Basis) (input : Row) (P : Row → Prop)
    (hx : ∀ a b, P a → P b → P (rowXor a b))
    (hb : ∀ p ∈ basis, P p.2) (hi : P input) :
    (∀ p ∈ (insert basis input).1, P p.2) ∧ P (insert basis input).2 := by
  let r := reduce basis input
  have hp : P r := reduce_closed basis input P hx hb hi
  by_cases hz : (reduce basis input).vector = 0
  · simpa [insert, hz, r] using (show (∀ p ∈ basis, P p.2) ∧ P r from ⟨hb, hp⟩)
  · simp only [insert, beq_iff_eq, hz, if_false]
    refine ⟨fun p hm => ?_, hp⟩
    rcases (mem_placePivot _ _ _).mp hm with rfl | hm
    · exact hp
    · exact hb p hm

theorem insert_span (basis : Basis) (input : Row) (w : Word) :
    InSpan (vectors (insert basis input).1) w ↔ InSpan (input.vector :: vectors basis) w := by
  let r := reduce basis input
  have hd : InSpan (vectors basis) (input.vector ^^^ r.vector) :=
    reduce_difference_span basis input
  by_cases hz : r.vector = 0
  · have hw : InSpan (vectors basis) input.vector := by simpa [hz] using hd
    simpa [insert, r, hz] using (show InSpan (vectors basis) w ↔
        InSpan (input.vector :: vectors basis) w from
      ⟨fun h => h.mono (fun _ hv => List.mem_cons_of_mem _ hv),
       fun h => h.subst (fun v hv => by
         rcases List.mem_cons.mp hv with rfl | hv
         · exact hw
         · exact .generator hv)⟩)
  · have he : ∀ v : Word, v ∈ vectors (insert basis input).1 ↔
          v ∈ r.vector :: vectors basis := by
      intro v
      have hzero : (reduce basis input).vector ≠ 0 := hz
      simp only [insert, beq_iff_eq, hzero, if_false, vectors, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases (mem_placePivot _ _ _).mp hp with rfl | hp
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      · intro hv
        rcases List.mem_cons.mp hv with h | h
        · exact ⟨(r.vector.log2, r), (mem_placePivot _ _ _).mpr (Or.inl rfl), h.symm⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          exact ⟨p, (mem_placePivot _ _ _).mpr (Or.inr hp), rfl⟩
    have extend (x : Word) : InSpan (vectors (insert basis input).1) x ↔
        InSpan (r.vector :: vectors basis) x :=
      ⟨fun h => h.mono (fun v => (he v).mp), fun h => h.mono (fun v => (he v).mpr)⟩
    rw [extend]
    have hr : InSpan (input.vector :: vectors basis) r.vector := by
      have h := InSpan.add (.generator (by simp) : InSpan (input.vector :: vectors basis) input.vector)
        (hd.mono (fun _ hv => List.mem_cons_of_mem _ hv))
      simpa [← Nat.xor_assoc] using h
    have hi : InSpan (r.vector :: vectors basis) input.vector := by
      have h := InSpan.add (hd.mono (fun _ hv => List.mem_cons_of_mem _ hv))
        (.generator (by simp) : InSpan (r.vector :: vectors basis) r.vector)
      simpa [Nat.xor_assoc] using h
    exact ⟨fun h => h.subst (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hr
      · exact .generator (List.mem_cons_of_mem _ hv)),
      fun h => h.subst (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hi
        · exact .generator (List.mem_cons_of_mem _ hv))⟩

def spanBasis (words : List Word) : Basis :=
  words.foldl (fun basis w => (insert basis ⟨w, 0⟩).1) []

theorem spanBasis_echelon (words : List Word) : Echelon (spanBasis words) := by
  have fold (ws : List Word) (b : Basis) (h : Echelon b) :
      Echelon (ws.foldl (fun b w => (insert b ⟨w, 0⟩).1) b) := by
    induction ws generalizing b with
    | nil => exact h
    | cons w ws ih => exact ih _ (h.insert ⟨w, 0⟩)
  exact fold words [] (by simp [Echelon])

theorem spanBasis_tag_zero (words : List Word) {p : Nat × Row} (hp : p ∈ spanBasis words) :
    p.2.tag = 0 := by
  have fold (ws : List Word) (b : Basis) (h : ∀ p ∈ b, p.2.tag = 0) :
      ∀ p ∈ ws.foldl (fun b w => (insert b ⟨w, 0⟩).1) b, p.2.tag = 0 := by
    induction ws generalizing b with
    | nil => exact h
    | cons w ws ih =>
      exact ih _ (insert_closed b ⟨w, 0⟩ (fun r => r.tag = 0)
        (fun x y hx hy => by simp [rowXor, hx, hy]) h rfl).1
  exact fold words [] (by simp) p hp

theorem spanBasis_exact (words : List Word) (w : Word) :
    InSpan (vectors (spanBasis words)) w ↔ InSpan words w := by
  let push (basis : Basis) (word : Word) : Basis := (insert basis ⟨word, 0⟩).1
  have general (words : List Word) (basis : Basis) :
      InSpan (vectors (words.foldl push basis)) w ↔ InSpan (words ++ vectors basis) w := by
    induction words generalizing basis with
    | nil => rfl
    | cons word words ih =>
      rw [List.foldl_cons, ih]
      constructor
      · intro h
        apply h.subst
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact .generator (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
        · apply (insert_span basis ⟨word, 0⟩ v).mp (.generator hv) |>.mono
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
      · intro h
        apply h.subst
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · apply InSpan.mono ((insert_span basis ⟨v, 0⟩ v).mpr (.generator (by simp)))
          exact fun x hx => List.mem_append_right _ hx
        · rcases List.mem_append.mp hv with hv | hv
          · exact .generator (List.mem_append_left _ hv)
          · apply InSpan.mono ((insert_span basis ⟨word, 0⟩ v).mpr
              (.generator (List.mem_cons_of_mem _ hv)))
            exact fun x hx => List.mem_append_right _ hx
  simpa [spanBasis, push, vectors] using general words []

def taggedBasis (words : List Word) : Basis :=
  words.zipIdx.foldl (fun basis (w, i) => (insert basis ⟨w, coordinate i⟩).1) []

def indexedBasis (words : List Word) : Basis :=
  words.foldl (fun basis w => (insert basis ⟨w, coordinate basis.length⟩).1) []

theorem foldBasis_echelon {α : Type} (words : List α) (tag : Basis → α → Row) (b : Basis)
    (he : Echelon b) : Echelon (words.foldl (fun b w => (insert b (tag b w)).1) b) := by
  induction words generalizing b with
  | nil => exact he
  | cons w ws ih => exact ih _ (he.insert (tag b w))

theorem taggedBasis_echelon (words : List Word) : Echelon (taggedBasis words) :=
  foldBasis_echelon words.zipIdx (fun _ (w, i) => ⟨w, coordinate i⟩) []
    (by simp [Echelon])

theorem indexedBasis_echelon (words : List Word) : Echelon (indexedBasis words) :=
  foldBasis_echelon words (fun b w => ⟨w, coordinate b.length⟩) [] (by simp [Echelon])

theorem foldBasis_span {α : Type} (words : List α) (tag : Basis → α → Row)
    (vec : α → Word) (hv : ∀ b w, (tag b w).vector = vec w) (b : Basis) (w : Word) :
    InSpan (vectors (words.foldl (fun b v => (insert b (tag b v)).1) b)) w ↔
      InSpan (words.map vec ++ vectors b) w := by
  induction words generalizing b with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.cons_append]
    rw [ih]
    have ins (u : Word) := insert_span b (tag b a) u
    simp only [hv] at ins
    constructor
    · intro h
      apply h.subst
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact .generator (List.mem_cons_of_mem _ (List.mem_append_left _ hu))
      · apply ((ins u).mp (.generator hu)).mono
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
    · intro h
      apply h.subst
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · apply ((ins (vec a)).mpr (.generator (by simp))).mono
        exact fun _ hx => List.mem_append_right _ hx
      · rcases List.mem_append.mp hu with hu | hu
        · exact .generator (List.mem_append_left _ hu)
        · apply ((ins u).mpr (.generator (List.mem_cons_of_mem _ hu))).mono
          exact fun _ hx => List.mem_append_right _ hx

theorem indexedBasis_span (words : List Word) (w : Word) :
    InSpan (vectors (indexedBasis words)) w ↔ InSpan words w := by
  simpa [indexedBasis, vectors] using
    foldBasis_span words (fun b v => ⟨v, coordinate b.length⟩) id (by simp) [] w

theorem taggedBasis_span (words : List Word) (w : Word) :
    InSpan (vectors (taggedBasis words)) w ↔ InSpan words w := by
  simpa [taggedBasis, vectors] using
    foldBasis_span words.zipIdx (fun _ (v, i) => ⟨v, coordinate i⟩) Prod.fst (by simp) [] w

theorem taggedBasis_preserves (words : List Word) (n k : Nat) (s t : Env)
    (h : ∀ p ∈ words.zipIdx, dot n s p.1 = dot k t (coordinate p.2)) :
    ∀ p ∈ taggedBasis words, dot n s p.2.vector = dot k t p.2.tag := by
  let P (r : Row) := dot n s r.vector = dot k t r.tag
  have closed (a b : Row) (ha : P a) (hb : P b) : P (rowXor a b) := by
    simp only [P, rowXor, dot_xor] at *
    rw [ha, hb]
  have aux (xs : List (Word × Nat)) (b : Basis) (hb : ∀ p ∈ b, P p.2)
      (hi : ∀ p ∈ xs, P ⟨p.1, coordinate p.2⟩) :
      ∀ p ∈ xs.foldl (fun b (w, i) => (insert b ⟨w, coordinate i⟩).1) b, P p.2 := by
    induction xs generalizing b with
    | nil => exact hb
    | cons x xs ih =>
      exact ih _ (insert_closed b ⟨x.1, coordinate x.2⟩ P closed hb (hi x (by simp))).1
        (fun p hm => hi p (List.mem_cons_of_mem _ hm))
  exact aux words.zipIdx [] (by simp) (fun p hp => h p hp)

def coordinates (basis : Basis) (w : Word) : Except String Word :=
  let r := reduce basis ⟨w, 0⟩
  if r.vector == 0 then .ok r.tag else .error "Form outside the computed span"

/-- A successful coordinate lookup preserves evaluation under any consistent
    assignment of values to the basis tags. -/
theorem coordinates_exact (basis : Basis) (w tag : Word) (n k : Nat) (s t : Env)
    (h : ∀ p ∈ basis, dot n s p.2.vector = dot k t p.2.tag)
    (hc : coordinates basis w = .ok tag) : dot n s w = dot k t tag := by
  have he := reduce_preserves_tag basis ⟨w, 0⟩ n k s t h
  by_cases hz' : (reduce basis ⟨w, 0⟩).vector = 0
  · simp [coordinates, hz'] at hc
    have htag : (reduce basis ⟨w, 0⟩).tag = tag := hc
    simpa [discrepancy, hz', htag, dot_zero, Eq.comm] using he
  · simp [coordinates, hz'] at hc

def rank (words : List Word) : Nat := (spanBasis words).length

def intersectStep (state : Basis × Basis) (w : Word) : Basis × Basis :=
    let (union, shared) := state
    let (union, r) := insert union ⟨w, w⟩
    (union, if r.vector == 0 then (insert shared ⟨r.tag, 0⟩).1 else shared)

def intersection (left right : List Word) : List Word :=
  vectors ((left.foldl intersectStep (spanBasis right, [])).2)

/-- Every output of the intersection construction belongs to both input spans. -/
theorem intersection_sound (left right : List Word) (w : Word)
    (hw : InSpan (intersection left right) w) : InSpan left w ∧ InSpan right w := by
  let P (r : Row) := InSpan left r.tag ∧ InSpan right (r.vector ^^^ r.tag)
  let Q (r : Row) := InSpan left r.vector ∧ InSpan right r.vector
  have pc (a b : Row) (ha : P a) (hb : P b) : P (rowXor a b) := by
    refine ⟨.add ha.1 hb.1, ?_⟩
    have he : (a.vector ^^^ b.vector) ^^^ (a.tag ^^^ b.tag) =
        (a.vector ^^^ a.tag) ^^^ (b.vector ^^^ b.tag) := by ac_rfl
    change InSpan right ((a.vector ^^^ b.vector) ^^^ (a.tag ^^^ b.tag))
    rw [he]
    exact .add ha.2 hb.2
  have qc (a b : Row) (ha : Q a) (hb : Q b) : Q (rowXor a b) :=
    ⟨.add ha.1 hb.1, .add ha.2 hb.2⟩
  have hi : ∀ p ∈ spanBasis right, P p.2 := by
    intro p hp
    have hz : p.2.tag = 0 := spanBasis_tag_zero right hp
    have hv : InSpan right p.2.vector :=
      (spanBasis_exact _ _).mp (.generator (List.mem_map.mpr ⟨p, hp, rfl⟩))
    exact ⟨by simp [hz, InSpan.zero], by simpa [hz] using hv⟩
  have step (xs : List Word) (state : Basis × Basis)
      (hin : ∀ v ∈ xs, v ∈ left) (hp : ∀ p ∈ state.1, P p.2)
      (hq : ∀ p ∈ state.2, Q p.2) :
      ∀ p ∈ (xs.foldl intersectStep state).2, Q p.2 := by
    induction xs generalizing state with
    | nil => exact hq
    | cons v xs ih =>
      have hv : P ⟨v, v⟩ := ⟨.generator (hin v (by simp)), by simp [InSpan.zero]⟩
      have hr := insert_closed state.1 ⟨v, v⟩ P pc hp hv
      simp only [List.foldl_cons]
      apply ih _ (fun x hm => hin x (List.mem_cons_of_mem _ hm))
      · exact hr.1
      · change ∀ p ∈ (if (insert state.1 ⟨v, v⟩).2.vector == 0 then
          (insert state.2 ⟨(insert state.1 ⟨v, v⟩).2.tag, 0⟩).1 else state.2), Q p.2
        by_cases hz : (insert state.1 ⟨v, v⟩).2.vector = 0
        · have htag : Q ⟨(insert state.1 ⟨v, v⟩).2.tag, 0⟩ :=
            ⟨hr.2.1, by simpa [hz] using hr.2.2⟩
          simpa [hz] using (insert_closed state.2 _ Q qc hq htag).1
        · simpa [hz] using hq
  have each : ∀ v ∈ intersection left right, InSpan left v ∧ InSpan right v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact step left (spanBasis right, []) (fun _ h => h) hi (by simp) p hp
  exact ⟨hw.subst (fun v hv => (each v hv).1), hw.subst (fun v hv => (each v hv).2)⟩

private inductive RowSpan (P : Row → Prop) : Row → Prop where
  | zero : RowSpan P ⟨0, 0⟩
  | generator {r} : P r → RowSpan P r
  | add {a b} : RowSpan P a → RowSpan P b → RowSpan P (rowXor a b)

private theorem RowSpan.subst {P Q : Row → Prop} {r : Row} (hr : RowSpan P r)
    (hs : ∀ a, P a → RowSpan Q a) : RowSpan Q r := by
  induction hr with
  | zero => exact .zero
  | generator ha => exact hs _ ha
  | add _ _ ha hb => exact .add ha hb

private def Seen (state : Basis × Basis) (r : Row) : Prop :=
  r ∈ state.1.map Prod.snd ∨ r.vector = 0 ∧ InSpan (vectors state.2) r.tag

private theorem reduce_difference_rows (basis : Basis) (r : Row) :
    RowSpan (· ∈ basis.map Prod.snd) (rowXor r (reduce basis r)) := by
  induction basis generalizing r with
  | nil => simpa [reduce] using (RowSpan.zero (P := (· ∈ ([] : List Row))))
  | cons q basis ih =>
    change RowSpan (· ∈ q.2 :: basis.map Prod.snd)
      (rowXor r (reduce basis (if r.vector.testBit q.1 then rowXor r q.2 else r)))
    split
    · have hh := (ih (rowXor r q.2)).subst (Q := (· ∈ q.2 :: basis.map Prod.snd))
          (fun _ hm => .generator (List.mem_cons_of_mem _ hm))
      have ha := RowSpan.add (.generator (List.mem_cons.mpr (Or.inl rfl))) hh
      have he : rowXor q.2 (rowXor r q.2) = r := by
        rw [rowXor_comm r q.2, ← rowXor_assoc, rowXor_self, zero_rowXor]
      rw [← rowXor_assoc, he] at ha
      exact ha
    · exact (ih r).subst (fun _ hm => .generator (List.mem_cons_of_mem _ hm))

private theorem insert_keeps (basis : Basis) (r : Row) {p : Nat × Row}
    (hp : p ∈ basis) : p ∈ (insert basis r).1 := by
  by_cases hn : (reduce basis r).vector = 0
  · simpa [insert, hn] using hp
  · simp [insert, hn, mem_placePivot, hp]

private theorem step_preserves (state : Basis × Basis) (v : Word) (r : Row)
    (hr : Seen state r) : Seen (intersectStep state v) r := by
  rcases hr with hr | ⟨hz, hh⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact Or.inl (List.mem_map.mpr ⟨p, insert_keeps state.1 ⟨v, v⟩ hp, rfl⟩)
  · apply Or.inr
    refine ⟨hz, ?_⟩
    by_cases h : (insert state.1 ⟨v, v⟩).2.vector = 0
    · simp only [intersectStep, beq_iff_eq, h, if_true]
      apply (insert_span _ _ _).mpr
      exact hh.mono (fun _ hm => List.mem_cons_of_mem _ hm)
    · simpa [intersectStep, h] using hh

private theorem step_adds (state : Basis × Basis) (v : Word) :
    RowSpan (Seen (intersectStep state v)) ⟨v, v⟩ := by
  let input : Row := ⟨v, v⟩
  let r := reduce state.1 input
  have hdiff : RowSpan (Seen (intersectStep state v)) (rowXor input r) :=
    (reduce_difference_rows state.1 input).subst
      (fun a ha => .generator (step_preserves state v a (.inl ha)))
  have hr : RowSpan (Seen (intersectStep state v)) r := by
    apply RowSpan.generator
    by_cases hz : r.vector = 0
    · apply Or.inr
      refine ⟨hz, ?_⟩
      have h0 : (insert state.1 input).2.vector = 0 := by simp [insert, r, hz]
      simp only [intersectStep, ← show input = ⟨v, v⟩ from rfl, beq_iff_eq, h0, if_true]
      apply (insert_span _ _ _).mpr
      have he : (insert state.1 input).2 = r := by simp [insert, r, hz]
      rw [he]
      exact .generator (by simp)
    · apply Or.inl
      refine List.mem_map.mpr ⟨(r.vector.log2, r), ?_, rfl⟩
      have hz' : (reduce state.1 input).vector ≠ 0 := hz
      change (r.vector.log2, r) ∈ (insert state.1 input).1
      simp [insert, hz', r, mem_placePivot]
  simpa [rowXor_assoc] using RowSpan.add hdiff hr

private theorem initial_right (right : List Word) {w : Word} (hw : InSpan right w) :
    RowSpan (Seen (spanBasis right, [])) ⟨w, 0⟩ := by
  have hp := (spanBasis_exact right w).mpr hw
  clear hw
  induction hp with
  | zero => exact .zero
  | generator hv =>
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hv
    have he : (⟨p.2.vector, 0⟩ : Row) = p.2 := Row.ext_eq _ _ rfl (spanBasis_tag_zero _ hm).symm
    rw [he]
    exact .generator (.inl (List.mem_map.mpr ⟨p, hm, rfl⟩))
  | add _ _ ha hb =>
    simpa [rowXor] using RowSpan.add ha hb

private theorem finished_ec (ws : List Word) (b : Basis × Basis) (hc : Echelon b.1) :
    Echelon (ws.foldl intersectStep b).1 := by
  induction ws generalizing b with
  | nil => exact hc
  | cons w ws ih => exact ih _ (hc.insert ⟨w, w⟩)

private theorem finished_span (ws : List Word) (b : Basis × Basis) :
    (∀ r, RowSpan (Seen b) r → RowSpan (Seen (ws.foldl intersectStep b)) r) ∧
      ∀ w, w ∈ ws → RowSpan (Seen (ws.foldl intersectStep b)) ⟨w, w⟩ := by
  induction ws generalizing b with
  | nil => simp (config := { contextual := true })
  | cons a ws ih =>
    obtain ⟨ht, hs⟩ := ih (intersectStep b a)
    constructor
    · exact fun r hr => ht r (hr.subst (fun r h => .generator (step_preserves b a r h)))
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ht _ (step_adds b w)
      · exact hs w hw

private theorem zero_vector_span {b : Basis × Basis} (he : Echelon b.1)
    {r : Row} (hr : RowSpan (Seen b) r) : InSpan (vectors b.2) (reduce b.1 r).tag := by
  induction hr with
  | zero => simpa using (InSpan.zero (words := vectors b.2))
  | generator h =>
    rcases h with h | ⟨hz, h⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      simpa [reduce_basis_row b.1 he hp] using (InSpan.zero (words := vectors b.2))
    · rename_i r
      cases r
      simp_all
  | add _ _ ha hb =>
    rw [reduce_linear]
    exact .add ha hb

theorem intersection_complete (left right : List Word) (w : Word)
    (hl : InSpan left w) (hr : InSpan right w) : InSpan (intersection left right) w := by
  let initial : Basis × Basis := (spanBasis right, [])
  let final := left.foldl intersectStep initial
  have ht := finished_span left initial
  have hl' : RowSpan (Seen final) ⟨w, w⟩ := by
    clear hr
    induction hl with
    | zero => exact .zero
    | generator hm => exact ht.2 _ hm
    | add _ _ ha hb => exact .add ha hb
  have hr' := ht.1 _ (initial_right right hr)
  have both := RowSpan.add hl' hr'
  have hs : RowSpan (Seen final) ⟨0, w⟩ := by simpa [rowXor] using both
  have he := finished_ec left initial (spanBasis_echelon right)
  simpa [intersection, final, initial] using zero_vector_span he hs

theorem intersection_exact (left right : List Word) (w : Word) :
    InSpan (intersection left right) w ↔ InSpan left w ∧ InSpan right w :=
  ⟨intersection_sound left right w, fun h => intersection_complete left right w h.1 h.2⟩

def cutRank (left right : List Word) : Nat := (intersection left right).length

def Equation.asRow (e : Equation) : Row := ⟨e.1, if e.2 then 1 else 0⟩

def equationBasis (basis : Basis) : List Equation → Option Basis
  | [] => some basis
  | eq :: rest =>
    let (next, r) := insert basis eq.asRow
    if r.vector == 0 && r.tag.testBit 0 then none else equationBasis next rest

def coordinateForm (basis : Basis) (i : Nat) : Form :=
  let r := reduce basis ⟨coordinate i, 0⟩
  (r.vector, r.tag.testBit 0)

def parameterize (n : Nat) (eqs : List Equation) : Option (Array Form) :=
  (equationBasis [] eqs).map fun basis => ((List.range n).map (coordinateForm basis)).toArray

private def clauseLE : List Form → List Form → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    match compare a.1 b.1 with
    | .lt => true
    | .gt => false
    | .eq =>
      if a.2 == b.2 then clauseLE as bs else !a.2

def formValue (n : Nat) (s : Env) (l : Form) : Bool := xor (dot n s l.1) l.2

def HoldsRow (n : Nat) (s : Env) (row : List Form) : Prop :=
  ∃ l ∈ row, formValue n s l = true

def ModelsAffine (n : Nat) (s : Env) (f : Formula) : Prop :=
  ∀ row ∈ f, HoldsRow n s row

private def trivialLiteral (row : List Form) (l : Form) : Bool :=
  if l.1 == 0 then l.2 else row.contains (l.1, !l.2)

private def cleanRow (row : List Form) : List Form :=
  (row.filter fun l => l.1 != 0).eraseDups.mergeSort (fun a b => a.1 ≤ b.1)

private def normalizeRow (row : List Form) : Option (List Form) :=
  if row.any (trivialLiteral row) then none else some (cleanRow row)

def normalize (f : Formula) : Formula :=
  (f.filterMap normalizeRow).eraseDups.mergeSort clauseLE

private theorem omitted_row (n : Nat) (s : Env) (row : List Form)
    (h : row.any (trivialLiteral row) = true) : HoldsRow n s row := by
  obtain ⟨⟨w, b⟩, hm, ht⟩ := List.any_eq_true.mp h
  by_cases hw : w = 0
  · subst w
    exact ⟨(0, b), hm, by simpa [trivialLiteral, formValue, dot_zero] using ht⟩
  · have htwin : (w, !b) ∈ row := by simpa [trivialLiteral, hw] using ht
    by_cases hval : formValue n s (w, b) = true
    · exact ⟨(w, b), hm, hval⟩
    · refine ⟨(w, !b), htwin, ?_⟩
      cases h : dot n s w <;> cases b <;> simp_all [formValue]

private theorem cleaned_row (n : Nat) (s : Env) (row : List Form)
    (h : row.any (trivialLiteral row) = false) :
    HoldsRow n s (cleanRow row) ↔ HoldsRow n s row := by
  have hmem (l : Form) : l ∈ cleanRow row ↔ l ∈ row ∧ l.1 ≠ 0 := by
    simp [cleanRow]
  constructor
  · rintro ⟨l, hm, hv⟩
    exact ⟨l, ((hmem l).mp hm).1, hv⟩
  · rintro ⟨⟨w, b⟩, hm, hv⟩
    have hw : w ≠ 0 := by
      intro e
      subst w
      have hb : b = true := by simpa [formValue, dot_zero] using hv
      have ha : row.any (trivialLiteral row) = true :=
        List.any_eq_true.mpr ⟨(0, b), hm, by simp [trivialLiteral, hb]⟩
      simp [h] at ha
    exact ⟨(w, b), (hmem _).mpr ⟨hm, hw⟩, hv⟩

theorem normalize_exact (n : Nat) (s : Env) (f : Formula) :
    ModelsAffine n s (normalize f) ↔ ModelsAffine n s f := by
  have hm (row : List Form) : row ∈ normalize f ↔ row ∈ f.filterMap normalizeRow := by
    simp [normalize]
  constructor
  · intro h row hr
    cases he : row.any (trivialLiteral row)
    · have ht : cleanRow row ∈ f.filterMap normalizeRow :=
        List.mem_filterMap.mpr ⟨row, hr, by simp [normalizeRow, he]⟩
      exact (cleaned_row n s row he).mp (h _ ((hm _).mpr ht))
    · exact omitted_row n s row he
  · intro h row hr
    obtain ⟨old, hold, hh⟩ := List.mem_filterMap.mp ((hm row).mp hr)
    cases he : old.any (trivialLiteral old)
    · have heq : cleanRow old = row := by simpa [normalizeRow, he] using hh
      rw [← heq]
      exact (cleaned_row n s old he).mpr (h _ hold)
    · simp [normalizeRow, he] at hh

def sortedCNF (f : CNF) : CNF :=
  (f.filterMap fun row =>
    if row.any (fun (x, sign) => row.contains (x, !sign)) then none
    else some (row.eraseDups.mergeSort (fun a b => a.1 ≤ b.1))).eraseDups

theorem sortedCNF_exact (f : CNF) (s : Env) : Models s (sortedCNF f) ↔ Models s f := by
  let redundant (row : Clause) := row.any (fun (x, sign) => row.contains (x, !sign))
  let canon (row : Clause) := row.eraseDups.mergeSort (fun a b => a.1 ≤ b.1)
  let step (row : Clause) := if redundant row then none else some (canon row)
  have hsort : sortedCNF f = (f.filterMap step).eraseDups := rfl
  have hc (r : Clause) : Holds s (canon r) ↔ Holds s r := by
    simp [canon, Holds]
  have ht (r : Clause) (hr : redundant r = true) : Holds s r := by
    obtain ⟨⟨x, sign⟩, hx, hb⟩ := List.any_eq_true.mp hr
    have hy : (x, !sign) ∈ r := by simpa using hb
    by_cases h : s x = sign
    · exact ⟨(x, sign), hx, h⟩
    · have he : s x = !sign := by cases sign <;> simp_all
      exact ⟨(x, !sign), hy, he⟩
  rw [hsort]
  constructor
  · intro h r hr
    by_cases he : redundant r = true
    · exact ht r he
    · apply (hc r).mp
      apply h
      exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨r, hr, by simp [step, he]⟩)
  · intro h r hr
    obtain ⟨old, hold, he⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hr)
    by_cases ht : redundant old = true
    · simp [step, ht] at he
    · have heq : canon old = r := by simpa [step, ht] using he
      rw [← heq]
      exact (hc old).mpr (h old hold)

private def opposite (x : Lit) : Lit := (x.1, !x.2)

private def signed (l : Lit) : Int :=
  let v := Int.ofNat (l.1 + 1)
  if l.2 then v else -v

private def signedLex : Clause → Clause → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then signedLex as bs else decide (signed a < signed b)

private def chooseTwin (f consumed : CNF) (row : Clause) : Option Nat :=
  (List.range row.length).find? fun i =>
    let twin := row.modify i opposite
    f.contains twin && !consumed.contains twin

private def complementStep (f : CNF) (state : CNF × CNF) (row : Clause) : CNF × CNF :=
  if state.1.contains row then state else
    match chooseTwin f state.1 row with
    | none => state
    | some i => (row :: row.modify i opposite :: state.1, row.eraseIdx i :: state.2)

private def complementSweep (f : CNF) : CNF × CNF :=
  (f.mergeSort signedLex).foldl (complementStep f) ([], [])

private def sweepResidual (f : CNF) (state : CNF × CNF) : CNF :=
  state.2 ++ f.filter (fun row => !state.1.contains row)

private theorem complementary_rows (s : Env) (row : Clause) (i : Nat)
    (hi : i < row.length) :
    (Holds s row ∧ Holds s (row.modify i opposite)) ↔ Holds s (row.eraseIdx i) := by
  induction row generalizing i with
  | nil => simp at hi
  | cons l row ih =>
    cases i with
    | zero =>
      obtain ⟨x, sign⟩ := l
      change (Holds s ((x, sign) :: row) ∧ Holds s ((x, !sign) :: row)) ↔ Holds s row
      cases hs : s x <;> cases sign <;> simp [holds_cons, hs]
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      change (Holds s (l :: row) ∧ Holds s (l :: row.modify i opposite)) ↔
        Holds s (l :: row.eraseIdx i)
      simp only [holds_cons]
      by_cases hl : s l.1 = l.2
      · simp [hl]
      · simpa [hl] using ih i hi

private theorem complementStep_exact (f : CNF) (state : CNF × CNF) (row : Clause)
    (s : Env) (hin : row ∈ f) :
    Models s (sweepResidual f (complementStep f state row)) ↔
      Models s (sweepResidual f state) := by
  by_cases hc : row ∈ state.1
  · simp [complementStep, hc]
  cases ht : chooseTwin f state.1 row with
  | none => simp [complementStep, hc, ht]
  | some i =>
    have hm := List.mem_of_find?_eq_some ht
    have hi := List.mem_range.mp hm
    have hw := List.find?_some ht
    have hpair : row.modify i opposite ∈ f ∧ row.modify i opposite ∉ state.1 := by
      simpa using hw
    rw [show complementStep f state row =
      (row :: row.modify i opposite :: state.1, row.eraseIdx i :: state.2) by
        simp [complementStep, hc, ht]]
    constructor
    · intro h
      have htail : Holds s (row.eraseIdx i) := h _ (by simp [sweepResidual])
      obtain ⟨ha, hb⟩ := (complementary_rows s row i hi).mpr htail
      intro c hmem
      by_cases hcr : c = row
      · exact hcr.symm ▸ ha
      by_cases hct : c = row.modify i opposite
      · exact hct.symm ▸ hb
      apply h
      have hkeep : c ∈ state.2 ∨ c ∈ f ∧ c ∉ state.1 := by simpa [sweepResidual] using hmem
      simpa [sweepResidual, hcr, hct] using
        (Or.inr hkeep : c = row.eraseIdx i ∨ c ∈ state.2 ∨ c ∈ f ∧ c ∉ state.1)
    · intro h c hmem
      rw [sweepResidual, List.cons_append, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · apply (complementary_rows s row i hi).mp
        exact ⟨h _ (by simp [sweepResidual, hin, hc]),
          h _ (by simp [sweepResidual, hpair.1, hpair.2])⟩
      · apply h
        have hm : c ∈ state.2 ∨ c ∈ f ∧ c ≠ row ∧ c ≠ row.modify i opposite ∧ c ∉ state.1 := by
          simpa using hmem
        rcases hm with h1 | ⟨h1, _, _, h2⟩
        · simp [sweepResidual, h1]
        · simp [sweepResidual, h1, h2]

private theorem complementSweep_exact (f : CNF) (s : Env) :
    Models s (sweepResidual f (complementSweep f)) ↔ Models s f := by
  have go (rows : CNF) (state : CNF × CNF) (h : ∀ r ∈ rows, r ∈ f) :
      Models s (sweepResidual f (rows.foldl (complementStep f) state)) ↔
        Models s (sweepResidual f state) := by
    induction rows generalizing state with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons]
      exact (ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))).trans
        (complementStep_exact f state r s (h r (by simp)))
  simpa [complementSweep, sweepResidual, Models] using go (f.mergeSort signedLex) ([], [])
    (fun r hr => List.mem_mergeSort.mp hr)

def foldComplements : Nat → CNF → CNF
  | 0, f => f
  | fuel + 1, f =>
    let sweep := complementSweep f
    let next := (sweepResidual f sweep).eraseDups
    if sweep.1.isEmpty || decide (f.length < next.length) then f
    else foldComplements fuel next

theorem foldComplements_exact (fuel : Nat) (f : CNF) (s : Env) :
    Models s (foldComplements fuel f) ↔ Models s f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    let next := (sweepResidual f (complementSweep f)).eraseDups
    change Models s (if (complementSweep f).1.isEmpty || decide (f.length < next.length)
      then f else foldComplements fuel next) ↔ _
    split
    · rfl
    · rw [ih]
      simpa only [next, Models, List.mem_eraseDups] using complementSweep_exact f s

theorem foldComplements_length (fuel : Nat) (f : CNF) :
    (foldComplements fuel f).length ≤ f.length := by
  induction fuel generalizing f with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    let next := (sweepResidual f (complementSweep f)).eraseDups
    change (if (complementSweep f).1.isEmpty || decide (f.length < next.length)
      then f else foldComplements fuel next).length ≤ _
    split
    · exact Nat.le_refl _
    · rename_i h
      have hn : ¬ f.length < next.length := by
        intro hgt
        apply h
        simp [hgt]
      exact Nat.le_trans (ih _) (Nat.le_of_not_gt hn)

theorem foldComplements_width (fuel limit : Nat) (f : CNF)
    (h : ∀ r ∈ f, r.length ≤ limit) : ∀ r ∈ foldComplements fuel f, r.length ≤ limit := by
  have rotate (src rows : CNF) (state : CNF × CNF) (hin : ∀ r ∈ rows, r ∈ src)
      (hw : ∀ r ∈ src, r.length ≤ limit)
      (hs : ∀ r ∈ state.2, r.length ≤ limit) :
      ∀ r ∈ (rows.foldl (complementStep src) state).2, r.length ≤ limit := by
    induction rows generalizing state with
    | nil => exact hs
    | cons a rows ih =>
      apply ih (complementStep src state a) (fun q hq => hin q (List.mem_cons_of_mem _ hq))
      intro q hq
      by_cases hc : a ∈ state.1
      · exact hs q (by simpa [complementStep, hc] using hq)
      · cases hi : chooseTwin src state.1 a with
        | none => exact hs q (by simpa [complementStep, hc, hi] using hq)
        | some i =>
          have hm : q = a.eraseIdx i ∨ q ∈ state.2 := by simpa [complementStep, hc, hi] using hq
          rcases hm with rfl | hm
          · exact Nat.le_trans (List.eraseIdx_sublist _ _).length_le (hw a (hin a (by simp)))
          · exact hs q hm
  induction fuel generalizing f with
  | zero => exact h
  | succ fuel ih =>
    let next := (sweepResidual f (complementSweep f)).eraseDups
    change ∀ r ∈ (if (complementSweep f).1.isEmpty || decide (f.length < next.length)
      then f else foldComplements fuel next), r.length ≤ limit
    split
    · exact h
    · apply ih
      intro r hr
      rcases List.mem_append.mp (List.mem_eraseDups.mp hr) with hm | hm
      · exact rotate f (f.mergeSort signedLex) ([], [])
          (fun r hr => List.mem_mergeSort.mp hr) h (by simp) r hm
      · exact h r (List.mem_filter.mp hm).1

def failedParity : Clause → Bool
  | [] => false
  | l :: rest => xor (!l.2) (failedParity rest)

def scope (row : Clause) : List Nat := row.map Prod.fst

def assignmentParity (s : Env) : List Nat → Bool
  | [] => false
  | x :: xs => xor (s x) (assignmentParity s xs)

def parityRows : List Nat → Bool → CNF
  | [], bit => if bit then [] else [[]]
  | x :: xs, bit => (parityRows xs bit).map ((x, true) :: ·) ++
    (parityRows xs (!bit)).map ((x, false) :: ·)

theorem parityRows_exact (s : Env) (vars : List Nat) (bit : Bool) :
    Models s (parityRows vars bit) ↔ assignmentParity s vars ≠ bit := by
  have prefix_models (l : Lit) (f : CNF) :
      Models s (f.map (l :: ·)) ↔ (s l.1 = l.2 ∨ Models s f) := by
    constructor
    · intro h
      by_cases hv : s l.1 = l.2
      · exact Or.inl hv
      · right
        intro c hc
        exact ((holds_cons s l c).mp (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))).resolve_left hv
    · rintro (h | h) c hc
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
        exact (holds_cons s l t).mpr (Or.inl h)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        exact (holds_cons s l t).mpr (Or.inr (h _ ht))
  induction vars generalizing bit with
  | nil => cases bit <;> simp [parityRows, assignmentParity, Models, Holds]
  | cons x xs ih =>
    simp only [parityRows, models_append, prefix_models, ih, assignmentParity]
    cases hs : s x <;> cases ha : assignmentParity s xs <;> cases bit <;> simp_all

theorem parityRows_mem (vars : List Nat) (bit : Bool) (row : Clause) :
    row ∈ parityRows vars bit ↔ scope row = vars ∧ failedParity row = bit := by
  induction vars generalizing row bit with
  | nil =>
    cases row <;> cases bit <;> simp [parityRows, scope, failedParity]
  | cons x xs ih =>
    cases row with
    | nil => simp [parityRows, scope]
    | cons l row =>
      obtain ⟨i, sign⟩ := l
      by_cases hi : i = x
      · subst i
        cases sign <;> cases bit <;> cases hf : failedParity row <;>
          simp_all [parityRows, scope, failedParity]
      · have hx : x ≠ i := Ne.symm hi
        cases sign <;> simp [parityRows, scope, failedParity, hi, hx]

def parityBucket (rows : CNF) (vars : List Nat) (bit : Bool) : CNF :=
  rows.filter (fun row => scope row == vars && failedParity row == bit)

def completeParity (bucket : CNF) (vars : List Nat) (bit : Bool) : Bool :=
  (parityRows vars bit).all bucket.contains

theorem completeParity_exact (s : Env) (rows : CNF) (vars : List Nat) (bit : Bool)
    (h : completeParity (parityBucket rows vars bit) vars bit = true) :
    Models s (parityBucket rows vars bit) ↔ assignmentParity s vars = !bit := by
  have he (r : Clause) : r ∈ parityBucket rows vars bit ↔ r ∈ parityRows vars bit := by
    constructor
    · intro hr
      exact (parityRows_mem vars bit r).mpr (by
        simpa [parityBucket, and_assoc] using (List.mem_filter.mp hr).2)
    · intro hr
      have hall := List.all_eq_true.mp h r hr
      simpa using hall
  have hm : Models s (parityBucket rows vars bit) ↔ Models s (parityRows vars bit) := by
    simp only [Models, he]
  rw [hm, parityRows_exact]
  cases bit <;> cases assignmentParity s vars <;> decide

abbrev ParitySystem := CNF × List (List Nat × Bool)

def ParitySystem.models (s : Env) (p : ParitySystem) : Prop :=
  Models s p.1 ∧ ∀ eq ∈ p.2, assignmentParity s eq.1 = eq.2

def ParitySystem.combine (a b : ParitySystem) : ParitySystem :=
  (a.1 ++ b.1, a.2 ++ b.2)

theorem ParitySystem.combine_exact (s : Env) (a b : ParitySystem) :
    (a.combine b).models s ↔ a.models s ∧ b.models s := by
  simp only [ParitySystem.models, ParitySystem.combine, models_append, List.mem_append,
    or_imp, forall_and]
  constructor
  · rintro ⟨⟨ha, hb⟩, ea, eb⟩
    exact ⟨⟨ha, ea⟩, ⟨hb, eb⟩⟩
  · rintro ⟨⟨ha, ea⟩, hb, eb⟩
    exact ⟨⟨ha, hb⟩, ea, eb⟩

private def extractBucket (rows : CNF) (vars : List Nat) (bit : Bool) : ParitySystem :=
  let bucket := parityBucket rows vars bit
  if completeParity bucket vars bit then ([], [(vars, !bit)]) else (bucket, [])

private theorem extractBucket_exact (s : Env) (rows : CNF) (vars : List Nat) (bit : Bool) :
    (extractBucket rows vars bit).models s ↔ Models s (parityBucket rows vars bit) := by
  by_cases h : completeParity (parityBucket rows vars bit) vars bit = true
  · rw [completeParity_exact s rows vars bit h]
    simp [extractBucket, h, ParitySystem.models, Models]
  · simp [extractBucket, h, ParitySystem.models]

private def extractScope (f : CNF) (vars : List Nat) : ParitySystem :=
  if vars.isEmpty then (f.filter (fun row => scope row == vars), [])
  else (extractBucket f vars false).combine (extractBucket f vars true)

private theorem extractScope_exact (s : Env) (f : CNF) (vars : List Nat) :
    (extractScope f vars).models s ↔ Models s (f.filter (fun row => scope row == vars)) := by
  by_cases h : vars.isEmpty = true
  · simp [extractScope, h, ParitySystem.models]
  · rw [extractScope, if_neg h, ParitySystem.combine_exact, extractBucket_exact, extractBucket_exact]
    constructor
    · rintro ⟨hf, ht⟩ row hr
      obtain ⟨hm, he⟩ := List.mem_filter.mp hr
      cases hb : failedParity row
      · apply hf row
        exact List.mem_filter.mpr ⟨hm, by simp [he, hb]⟩
      · apply ht row
        exact List.mem_filter.mpr ⟨hm, by simp [he, hb]⟩
    · intro hs
      constructor <;> intro row hr <;>
        obtain ⟨hm, he⟩ := List.mem_filter.mp hr <;>
        simp only [Bool.and_eq_true] at he <;>
        exact hs row (List.mem_filter.mpr ⟨hm, he.1⟩)

def extractParities (f : CNF) : ParitySystem :=
  ((f.map scope).eraseDups.map (extractScope f)).foldr ParitySystem.combine ([], [])

theorem extractParities_supported (f : CNF) :
    (∀ r ∈ (extractParities f).1, r ∈ f) ∧
    (∀ e ∈ (extractParities f).2, e.1 ∈ f.map scope) := by
  let Supported (p : ParitySystem) := (∀ r ∈ p.1, r ∈ f) ∧
    (∀ e ∈ p.2, e.1 ∈ f.map scope)
  have combine (a b : ParitySystem) (ha : Supported a) (hb : Supported b) :
      Supported (a.combine b) := by
    refine ⟨fun r hr => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp hr with h | h
      · exact ha.1 r h
      · exact hb.1 r h
    · rcases List.mem_append.mp he with h | h
      · exact ha.2 e h
      · exact hb.2 e h
  have bucket (xs : List Nat) (b : Bool) (hx : xs ∈ f.map scope) :
      Supported (extractBucket f xs b) := by
    change Supported (if completeParity (parityBucket f xs b) xs b then
      ([], [(xs, !b)]) else (parityBucket f xs b, []))
    split
    · refine ⟨by simp, ?_⟩
      intro e he
      have heq : e = (xs, !b) := by simpa only [List.mem_singleton] using he
      rw [heq]
      exact hx
    · exact ⟨fun r hr => (List.mem_filter.mp hr).1, by simp⟩
  have each (xs : List Nat) (hx : xs ∈ f.map scope) : Supported (extractScope f xs) := by
    unfold extractScope
    split
    · exact ⟨fun r hr => (List.mem_filter.mp hr).1, by simp⟩
    · exact combine _ _ (bucket _ _ hx) (bucket _ _ hx)
  have fold (scopes : List (List Nat)) (h : ∀ xs ∈ scopes, xs ∈ f.map scope) :
      Supported ((scopes.map (extractScope f)).foldr ParitySystem.combine ([], [])) := by
    induction scopes with
    | nil => simp [Supported]
    | cons xs scopes ih =>
      exact combine _ _ (each xs (h xs (by simp))) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))
  exact fold (f.map scope).eraseDups (fun xs h => List.mem_eraseDups.mp h)

theorem extractParities_exact (s : Env) (f : CNF) :
    (extractParities f).models s ↔ Models s f := by
  have each (scopes : List (List Nat)) :
      (List.foldr ParitySystem.combine ([], []) (scopes.map (extractScope f))).models s ↔
        ∀ vars ∈ scopes, Models s (f.filter (fun row => scope row == vars)) := by
    induction scopes with
    | nil => simp [ParitySystem.models, Models]
    | cons vars scopes ih =>
      simp [ParitySystem.combine_exact, extractScope_exact, ih]
  rw [extractParities, each]
  constructor
  · intro h row hr
    have hm : scope row ∈ (f.map scope).eraseDups := by
      simpa only [List.mem_eraseDups] using List.mem_map.mpr ⟨row, hr, rfl⟩
    exact h (scope row) hm row (List.mem_filter.mpr ⟨hr, by simp⟩)
  · intro h vars _ row hr
    exact h row (List.mem_filter.mp hr).1

inductive Preprocessed where
  | contradictory
  | residual (dimension : Nat) (formula : Formula)
  deriving Repr

def canonicalInput (input : CNF) : CNF :=
  let f := sortedCNF input
  (foldComplements f.length f).mergeSort signedLex

theorem eraseDups_length_le {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  have scan (rest acc : List α) :
      (List.eraseDupsBy.loop (· == ·) rest acc).length ≤ rest.length + acc.length := by
    induction rest generalizing acc with
    | nil => simp [List.eraseDupsBy.loop]
    | cons x rest ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · have h := ih acc
        simp only [List.length_cons] at h ⊢
        omega
      · have h := ih (x :: acc)
        simp only [List.length_cons] at h ⊢
        omega
  simpa [List.eraseDups, List.eraseDupsBy] using scan xs []

theorem sortedCNF_length (input : CNF) : (sortedCNF input).length ≤ input.length := by
  unfold sortedCNF
  exact Nat.le_trans (eraseDups_length_le _) (List.length_filterMap_le _ _)

theorem canonicalInput_length (input : CNF) : (canonicalInput input).length ≤ input.length := by
  rw [canonicalInput, List.length_mergeSort]
  exact Nat.le_trans (foldComplements_length _ _) (sortedCNF_length _)

theorem normalize_length (f : Formula) : (normalize f).length ≤ f.length := by
  unfold normalize
  rw [List.length_mergeSort]
  exact Nat.le_trans (eraseDups_length_le _) (List.length_filterMap_le _ _)

theorem normalize_width (f : Formula) (maxWidth : Nat)
    (h : ∀ r ∈ f, r.length ≤ maxWidth) :
    ∀ r ∈ normalize f, r.length ≤ maxWidth := by
  intro r hr
  obtain ⟨old, hm, ho⟩ := List.mem_filterMap.mp
    (List.mem_eraseDups.mp (List.mem_mergeSort.mp hr))
  by_cases he : old.any (trivialLiteral old) = true
  · simp [normalizeRow, he] at ho
  · have hrow : cleanRow old = r := by simpa [normalizeRow, he] using ho
    rw [← hrow, cleanRow, List.length_mergeSort]
    exact Nat.le_trans (eraseDups_length_le _) (Nat.le_trans (List.length_filter_le ..) (h old hm))

theorem extractParities_rows_le (f : CNF) :
    (extractParities f).1.length ≤ 2 * f.length * f.length := by
  have bucket (xs : List Nat) (b : Bool) : (extractBucket f xs b).1.length ≤ f.length := by
    unfold extractBucket
    dsimp only
    split
    · simp
    · exact List.length_filter_le ..
  have each (xs : List Nat) : (extractScope f xs).1.length ≤ 2 * f.length := by
    unfold extractScope
    split
    · have hl := List.length_filter_le (p := fun r => scope r == xs) (l := f)
      exact Nat.le_trans hl (by omega)
    · have h := Nat.add_le_add (bucket xs false) (bucket xs true)
      simpa [ParitySystem.combine, Nat.two_mul] using h
  have fold (scopes : List (List Nat)) :
      ((scopes.map (extractScope f)).foldr ParitySystem.combine ([], [])).1.length ≤
        2 * f.length * scopes.length := by
    induction scopes with
    | nil => simp
    | cons xs rest ih =>
      simp only [List.map_cons, List.foldr_cons, ParitySystem.combine, List.length_append, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]
      have h := each xs
      omega
  exact Nat.le_trans (fold _) (Nat.mul_le_mul_left _ (by
    simpa using eraseDups_length_le (f.map scope)))

theorem canonicalInput_exact (input : CNF) (s : Env) :
    Models s (canonicalInput input) ↔ Models s input := by
  have hm : Models s (canonicalInput input) ↔
      Models s (foldComplements (sortedCNF input).length (sortedCNF input)) := by
    simp [canonicalInput, Models]
  exact hm.trans ((foldComplements_exact _ _ _).trans (sortedCNF_exact _ _))


theorem extractParities_equations_le (f : CNF) :
    (extractParities f).2.length ≤ 2 * f.length := by
  have bucket (xs : List Nat) (b : Bool) : (extractBucket f xs b).2.length ≤ 1 := by
    dsimp only [extractBucket]
    split <;> simp
  have each (xs : List Nat) : (extractScope f xs).2.length ≤ 2 := by
    unfold extractScope
    split
    · simp
    · simpa [ParitySystem.combine] using Nat.add_le_add (bucket xs false) (bucket xs true)
  have fold (scopes : List (List Nat)) :
      ((scopes.map (extractScope f)).foldr ParitySystem.combine ([], [])).2.length ≤
        2 * scopes.length := by
    induction scopes with
    | nil => simp
    | cons xs rest ih =>
      have hx := each xs
      simp only [List.map_cons, List.foldr_cons, ParitySystem.combine, List.length_append,
        List.length_cons]
      omega
  exact Nat.le_trans (fold _) (Nat.mul_le_mul_left 2
    (by simpa only [List.length_map] using eraseDups_length_le (f.map scope)))


def occurringVars (f : CNF) : List Nat :=
  (f.flatMap scope).eraseDups.mergeSort (· ≤ ·)

def parityMask (vars : List Nat) : List Nat → Word
  | [] => 0
  | x :: xs => coordinate (vars.idxOf x) ^^^ parityMask vars xs

def compileLiteral (vars : List Nat) (fs : Array Form) (l : Lit) : Except String Form :=
  match fs[vars.idxOf l.1]? with
  | none => .error "Missing affine form"
  | some (w, off) => .ok (w, xor off (!l.2))

def compileResidual (vars : List Nat) (fs : Array Form) (f : CNF) : Except String Formula :=
  f.mapM fun row => row.mapM (compileLiteral vars fs)

private theorem mapM_sizes {α β : Type} (map : α → Except String β)
    (xs : List α) (ys : List β) (h : xs.mapM map = .ok ys) :
    xs.length = ys.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, map x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    have he : [] = ys := Except.ok.inj h
    simp [← he]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : map x with
    | error msg => rw [hx] at h; cases h
    | ok y =>
      cases hs : xs.mapM map with
      | error msg => rw [hx, hs] at h; cases h
      | ok rest =>
        rw [hx, hs] at h
        have he : y :: rest = ys := Except.ok.inj h
        subst ys
        obtain ⟨hl, hem⟩ := ih rest hs
        refine ⟨by simp [hl], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨a, ha, eq⟩ := hem z hz
          exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩

theorem compileResidual_sizes (vars : List Nat) (fs : Array Form) (f : CNF) (out : Formula)
    (h : compileResidual vars fs f = .ok out) :
    out.length = f.length ∧ ∀ row ∈ out, ∃ r ∈ f, row.length = r.length := by
  have hm : f.mapM (fun r : Clause => r.mapM (compileLiteral vars fs)) = .ok out := h
  obtain ⟨hl, hp⟩ := mapM_sizes (fun r : Clause => r.mapM (compileLiteral vars fs)) f out hm
  refine ⟨hl.symm, fun r hr => ?_⟩
  obtain ⟨raw, hm, he⟩ := hp r hr
  exact ⟨raw, hm, (mapM_sizes _ _ _ he).1.symm⟩

def finishPreprocess (vars : List Nat) (p : ParitySystem) : Except String Preprocessed :=
  let equations := p.2.map fun (vs, rhs) => (parityMask vars vs, rhs)
  match parameterize vars.length equations with
  | none => .ok .contradictory
  | some forms => (compileResidual vars forms p.1).map fun formula =>
    .residual vars.length (normalize formula)

def preprocess (input : CNF) : Except String Preprocessed :=
  if (sortedCNF input).any (fun row => row.length > 3) then .error "Expected width-at-most-three CNF"
  else
    let f := canonicalInput input
    finishPreprocess (occurringVars f) (extractParities f)

theorem preprocess_sizes (input : CNF) (n : Nat) (rows : Formula)
    (h : preprocess input = .ok (.residual n rows)) :
    (∀ row ∈ rows, row.length ≤ 3) ∧ rows.length ≤ 2 * input.length * input.length := by
  let f := canonicalInput input
  let p := extractParities f
  let vars := occurringVars f
  let es := p.2.map fun (vs, rhs) => (parityMask vars vs, rhs)
  have hsorted : ∀ r ∈ sortedCNF input, r.length ≤ 3 := by
    by_cases hc : ((sortedCNF input).any (fun row => decide (row.length > 3))) = true
    · unfold preprocess at h
      rw [if_pos hc] at h
      cases h
    · intro r hr
      exact Nat.le_of_not_gt (fun hgt => hc (List.any_eq_true.mpr ⟨r, hr, by simp [hgt]⟩))
  have hw : ∀ r ∈ f, r.length ≤ 3 := by
    intro r hr
    have hm : r ∈ foldComplements (sortedCNF input).length (sortedCNF input) :=
      List.mem_mergeSort.mp hr
    exact foldComplements_width _ _ _ hsorted r hm
  have hfinish : finishPreprocess vars p = .ok (.residual n rows) := by
    unfold preprocess at h
    split at h
    · cases h
    · exact h
  change (match parameterize vars.length es with
    | none => Except.ok Preprocessed.contradictory
    | some fs => (compileResidual vars fs p.1).map fun fo => .residual vars.length (normalize fo))
      = Except.ok (.residual n rows) at hfinish
  cases hp : parameterize vars.length es with
  | none => rw [hp] at hfinish; cases hfinish
  | some fs =>
    simp only [hp] at hfinish
    cases hc : compileResidual vars fs p.1 with
    | error msg => rw [hc] at hfinish; cases hfinish
    | ok fo =>
      rw [hc] at hfinish
      have he : Preprocessed.residual vars.length (normalize fo) = .residual n rows := Except.ok.inj hfinish
      cases he
      obtain ⟨hl, hz⟩ := compileResidual_sizes vars fs p.1 fo hc
      refine ⟨normalize_width _ _ (fun r hr => ?_), ?_⟩
      · obtain ⟨old, hold, he⟩ := hz r hr
        rw [he]
        exact hw old ((extractParities_supported f).1 old hold)
      · have hs := normalize_length fo
        rw [hl] at hs
        exact Nat.le_trans hs (Nat.le_trans (extractParities_rows_le f)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (canonicalInput_length input)) (canonicalInput_length input)))

theorem canonical_dimension_le (input : CNF)
    (hsorted : ∀ r ∈ sortedCNF input, r.length ≤ 3) :
    (occurringVars (canonicalInput input)).length ≤ 3 * input.length := by
  let f := canonicalInput input
  let vars := occurringVars f
  have hwidth : ∀ r ∈ f, r.length ≤ 3 := by
    intro r hr
    have hm : r ∈ foldComplements (sortedCNF input).length (sortedCNF input) :=
      List.mem_mergeSort.mp hr
    exact foldComplements_width _ _ _ hsorted r hm
  have sumWidth (cs : CNF) (h : ∀ r ∈ cs, r.length ≤ 3) :
      (cs.flatMap scope).length ≤ 3 * cs.length := by
    induction cs with
    | nil => simp
    | cons r rs ih =>
      have hr := h r (by simp)
      have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, scope, List.length_map]
      omega
  have hv : vars.length ≤ (f.flatMap scope).length := by
    simpa [vars, occurringVars] using eraseDups_length_le (f.flatMap scope)
  exact Nat.le_trans hv (Nat.le_trans (sumWidth f hwidth)
    (Nat.mul_le_mul_left _ (canonicalInput_length input)))

theorem preprocess_dimension_le (input : CNF) (n : Nat) (rows : Formula)
    (h : preprocess input = .ok (.residual n rows)) : n ≤ 3 * input.length := by
  let f := canonicalInput input
  let vars := occurringVars f
  let p := extractParities f
  let es := p.2.map fun (vs, rhs) => (parityMask vars vs, rhs)
  have hn : n = vars.length := by
    have hfin : finishPreprocess vars p = .ok (.residual n rows) := by
      unfold preprocess at h
      split at h
      · cases h
      · exact h
    change (match parameterize vars.length es with
      | none => Except.ok Preprocessed.contradictory
      | some fs => (compileResidual vars fs p.1).map fun fo => .residual vars.length (normalize fo))
        = .ok (.residual n rows) at hfin
    cases hp : parameterize vars.length es with
    | none => rw [hp] at hfin; cases hfin
    | some fs =>
      simp only [hp] at hfin
      cases hc : compileResidual vars fs p.1 with
      | error msg => rw [hc] at hfin; cases hfin
      | ok compiled =>
        rw [hc] at hfin
        have he : Preprocessed.residual vars.length (normalize compiled) = .residual n rows :=
          Except.ok.inj hfin
        cases he
        rfl
  have hsorted : ∀ r ∈ sortedCNF input, r.length ≤ 3 := by
    by_cases hc : ((sortedCNF input).any (fun row => decide (row.length > 3))) = true
    · unfold preprocess at h
      rw [if_pos hc] at h
      cases h
    · intro r hr
      exact Nat.le_of_not_gt (fun hgt => hc (List.any_eq_true.mpr ⟨r, hr, by simp [hgt]⟩))
  rw [hn]
  exact canonical_dimension_le input hsorted


private def clauseLookupVisits (clause : Clause) : CNF → Nat
  | [] => 0
  | row :: rows => if row == clause then 1 else 1 + clauseLookupVisits clause rows

private theorem clauseLookupVisits_le (clause : Clause) (rows : CNF) :
    clauseLookupVisits clause rows ≤ rows.length := by
  induction rows with
  | nil => simp [clauseLookupVisits]
  | cons r rs ih =>
    simp only [clauseLookupVisits, List.length_cons]
    split <;> first | omega | (dsimp only; omega)

private def parityCheckVisits (bucket : CNF) : CNF → Nat
  | [] => 0
  | row :: rows =>
    clauseLookupVisits row bucket + (if bucket.contains row then parityCheckVisits bucket rows else 0)

private theorem parityCheckVisits_le (bucket rows : CNF) :
    parityCheckVisits bucket rows ≤ rows.length * bucket.length := by
  induction rows with
  | nil => simp [parityCheckVisits]
  | cons r rs ih =>
    have hr := clauseLookupVisits_le r bucket
    simp only [parityCheckVisits, List.length_cons, Nat.succ_mul]
    split <;> first | omega | (dsimp only; omega)

private theorem parityRows_count (vars : List Nat) (bit : Bool) :
    (parityRows vars bit).length ≤ 2^vars.length := by
  induction vars generalizing bit with
  | nil => cases bit <;> decide
  | cons v vs ih =>
    simp only [parityRows, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
    have hf := ih bit
    have ht := ih (!bit)
    omega

private def scopeScanVisits (f : CNF) (vars : List Nat) : Nat :=
  if vars.isEmpty then f.length
  else
    let scan := fun bit => parityCheckVisits (parityBucket f vars bit) (parityRows vars bit)
    f.length + scan false + f.length + scan true

private theorem scopeScanVisits_le (f : CNF) (vars : List Nat) (hv : vars.length ≤ 3) :
    scopeScanVisits f vars ≤ 18 * f.length := by
  have bound (bit : Bool) : parityCheckVisits (parityBucket f vars bit) (parityRows vars bit) ≤
      8 * f.length := by
    have hsize := Nat.le_trans (parityRows_count vars bit)
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hv)
    exact Nat.le_trans (parityCheckVisits_le _ _)
      (Nat.mul_le_mul hsize (List.length_filter_le _ _))
  have hf := bound false
  have ht := bound true
  unfold scopeScanVisits
  split <;> first | omega | (dsimp only; omega)

/-- Predicate visits in bucket scans and clause equality probes in the
parity-completeness tests. The charge follows the short-circuit tests;
scope deduplication and pattern construction are separate work. -/
def parityScanVisits (f : CNF) : Nat :=
  (((f.map scope).eraseDups).map (scopeScanVisits f)).sum

theorem parityScanVisits_le (f : CNF) (h : ∀ row ∈ f, row.length ≤ 3) :
    parityScanVisits f ≤ 18 * f.length^2 := by
  have aux (vars : List (List Nat)) (hw : ∀ xs ∈ vars, xs.length ≤ 3) :
      (vars.map (scopeScanVisits f)).sum ≤ vars.length * (18 * f.length) := by
    induction vars with
    | nil => simp
    | cons v vs ih =>
      have hv := scopeScanVisits_le f v (hw v (by simp))
      have ht := ih (fun xs hm => hw xs (List.mem_cons_of_mem _ hm))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  let scopes := (f.map scope).eraseDups
  have hscope : ∀ xs ∈ scopes, xs.length ≤ 3 := by
    intro xs hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hx)
    simpa [scope] using h r hr
  have hs : scopes.length ≤ f.length := by
    simpa [scopes] using eraseDups_length_le (f.map scope)
  have he := Nat.mul_le_mul_right (18 * f.length) hs
  calc
    parityScanVisits f ≤ scopes.length * (18 * f.length) := aux scopes hscope
    _ ≤ f.length * (18 * f.length) := he
    _ = _ := by rw [Nat.pow_two]; ac_rfl

/-- Parity scans only run after the solver's canonical width gate passes. -/
def preprocessingParityVisits (input : CNF) : Nat :=
  if (sortedCNF input).any (fun row => row.length > 3) then 0
  else parityScanVisits (canonicalInput input)

theorem preprocessingParityVisits_le (input : CNF) :
    preprocessingParityVisits input ≤ 18 * input.length^2 := by
  unfold preprocessingParityVisits
  split
  · exact Nat.zero_le _
  · rename_i hgate
    have hsorted : ∀ r ∈ sortedCNF input, r.length ≤ 3 := by
      intro r hr
      exact Nat.le_of_not_gt (fun hgt => hgate (List.any_eq_true.mpr ⟨r, hr, by simp [hgt]⟩))
    have hwidth : ∀ r ∈ canonicalInput input, r.length ≤ 3 := by
      intro r hr
      exact foldComplements_width _ _ _ hsorted r (List.mem_mergeSort.mp hr)
    exact Nat.le_trans (parityScanVisits_le _ hwidth)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (canonicalInput_length input) 2))


end GuardedPooling.Affine
