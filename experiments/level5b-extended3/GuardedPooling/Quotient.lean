import GuardedPooling.Affine
import GuardedPooling.LinearEval
import GuardedPooling.Parameters

namespace GuardedPooling.Affine

def forms (f : Formula) : List Word :=
  ((f.flatMap fun row => row.map Prod.fst).filter (· != 0)).eraseDups

def boundary (outside : Formula) (localForms : List Word) : List Word :=
  intersection localForms (forms outside)

inductive QuotientTree where
  | leaf (clause : List Form) (boundary : List Word)
  | join (left right : QuotientTree) (boundary : List Word)
  deriving Repr

def QuotientTree.formula : QuotientTree → Formula
  | .leaf row _ => [row]
  | .join a b _ => a.formula ++ b.formula

def QuotientTree.nodes : QuotientTree → Nat
  | .leaf .. => 1
  | .join a b _ => a.nodes + b.nodes + 1

theorem QuotientTree.nodes_eq (t : QuotientTree) : t.nodes + 1 = 2 * t.formula.length := by
  induction t with
  | leaf => rfl
  | join a b ha hb =>
    simp only [nodes, formula, List.length_append]
    omega

def QuotientTree.within (cap : Nat) : QuotientTree → Prop
  | .leaf _ cut => cut.length ≤ cap
  | .join a b cut => cut.length ≤ cap ∧ a.within cap ∧ b.within cap

def QuotientTree.check (cap : Nat) : QuotientTree → Bool
  | .leaf _ cut => cut.length ≤ cap
  | .join a b cut => decide (cut.length ≤ cap) && a.check cap && b.check cap

theorem QuotientTree.check_exact (tree : QuotientTree) (cap : Nat) :
    tree.check cap = true ↔ tree.within cap := by
  induction tree with
  | leaf => simp [check, within]
  | join a b cut ha hb => simp [check, within, ha, hb, and_assoc]

private structure Group where
  start : Nat
  count : Nat
  tree : QuotientTree

def groupBoundary (f : Formula) (start count : Nat) : List Word :=
  boundary (f.take start ++ f.drop (start + count)) (forms ((f.drop start).take count))

private def pairGroups (f : Formula) (cap : Nat) : List Group → Option (List Group)
  | a :: b :: rest => do
    let cut := groupBoundary f a.start (a.count + b.count)
    if cut.length > cap then none
    else
      let pending ← pairGroups f cap rest
      some (⟨a.start, a.count + b.count, .join a.tree b.tree cut⟩ :: pending)
  | rest => some rest

private def balance (f : Formula) (cap : Nat) : Nat → List Group → Option QuotientTree
  | _, [group] => some group.tree
  | 0, _ => none
  | fuel + 1, groups => do
    let next ← pairGroups f cap groups
    balance f cap fuel next

private def groupRows (groups : List Group) : Formula :=
  groups.flatMap (·.tree.formula)

private theorem pairGroups_rows (f : Formula) (cap : Nat) (groups next : List Group)
    (h : pairGroups f cap groups = some next) : groupRows next = groupRows groups := by
  have aux (fuel : Nat) (gs out : List Group) (hn : gs.length ≤ fuel)
      (ho : pairGroups f cap gs = some out) : groupRows out = groupRows gs := by
    induction fuel generalizing gs out with
    | zero =>
      have he : gs = [] := List.length_eq_zero_iff.mp (by omega)
      subst gs
      have he' : [] = out := Option.some.inj ho
      rw [he']
    | succ fuel ih =>
      rcases gs with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · have he : [] = out := Option.some.inj ho
        rw [he]
      · have he : [a] = out := Option.some.inj ho
        rw [he]
      · by_cases hc : (groupBoundary f a.start (a.count + b.count)).length > cap
        · simp [pairGroups, hc] at ho
        · cases hp : pairGroups f cap rest with
          | none => simp [pairGroups, hc, hp, bind, Option.bind] at ho
          | some joined =>
            simp [pairGroups, hc, hp, bind, Option.bind] at ho
            subst out
            have hi := ih rest joined (by simp at hn; omega) hp
            simp [groupRows, QuotientTree.formula, List.append_assoc]
            exact hi
  exact aux groups.length groups next (Nat.le_refl _) h

private theorem balance_rows (f : Formula) (cap fuel : Nat) (groups : List Group)
    (t : QuotientTree) (h : balance f cap fuel groups = some t) : t.formula = groupRows groups := by
  induction fuel generalizing groups with
  | zero =>
    cases groups with
    | nil => cases h
    | cons a as =>
      cases as with
      | nil =>
        have he : a.tree = t := Option.some.inj h
        simp [← he, groupRows]
      | cons b bs => cases h
  | succ fuel ih =>
    cases groups with
    | nil =>
      change balance f cap fuel [] = some t at h
      exact ih _ h
    | cons a as =>
      cases as with
      | nil =>
        have he : a.tree = t := Option.some.inj h
        simp [← he, groupRows]
      | cons b bs =>
        change (pairGroups f cap (a :: b :: bs)).bind (balance f cap fuel) = some t at h
        cases hs : pairGroups f cap (a :: b :: bs) with
        | none => simp [hs] at h
        | some next =>
          exact (ih next (by simpa [hs] using h)).trans (pairGroups_rows f cap _ next hs)

/-- Every cut is tested before any row enumeration begins. -/
def planQuotient (f : Formula) (cap : Nat) : Option QuotientTree := do
  let leaves ← f.zipIdx.mapM fun (row, i) =>
    let cut := groupBoundary f i 1
    if cut.length > cap then none else some (⟨i, 1, .leaf row cut⟩ : Group)
  let tree ← balance f cap leaves.length leaves
  if tree.check cap then some tree else none

theorem planQuotient_within (f : Formula) (cap : Nat) (t : QuotientTree)
    (h : planQuotient f cap = some t) : t.within cap := by
  unfold planQuotient at h
  cases hleaves : f.zipIdx.mapM (fun (row, i) =>
      let cut := groupBoundary f i 1
      if cut.length > cap then none else some (⟨i, 1, .leaf row cut⟩ : Group)) with
  | none => simp [hleaves] at h
  | some leaves =>
    cases htree : balance f cap leaves.length leaves with
    | none => simp [hleaves, htree] at h
    | some tree =>
      by_cases hc : tree.check cap = true
      · have he : tree = t := by simpa [hleaves, htree, hc] using h
        exact he ▸ (tree.check_exact cap).mp hc
      · simp [hleaves, htree, hc] at h

theorem planQuotient_formula (f : Formula) (cap : Nat) (t : QuotientTree)
    (h : planQuotient f cap = some t) : t.formula = f := by
  let leaf := fun (row, i) =>
    let cut := groupBoundary f i 1
    if cut.length > cap then none else some (⟨i, 1, .leaf row cut⟩ : Group)
  have rows (xs : List (List Form × Nat)) (ls : List Group) (h : xs.mapM leaf = some ls) :
      groupRows ls = xs.map Prod.fst := by
    induction xs generalizing ls with
    | nil =>
      have he : [] = ls := Option.some.inj h
      subst ls
      rfl
    | cons x xs ih =>
      obtain ⟨r, i⟩ := x
      by_cases hc : (groupBoundary f i 1).length > cap
      · have hx : leaf (r, i) = none := by simp [leaf, hc]
        simp [List.mapM_cons, hx, bind, Option.bind] at h
      · let g : Group := ⟨i, 1, .leaf r (groupBoundary f i 1)⟩
        have hx : leaf (r, i) = some g := by simp [leaf, hc, g]
        cases hs : xs.mapM leaf with
        | none => simp [List.mapM_cons, hx, hs, bind, Option.bind] at h
        | some rest =>
          simp [List.mapM_cons, hx, hs, bind, Option.bind] at h
          subst ls
          simp [groupRows, g, QuotientTree.formula, ← ih rest hs]
  change (do let leaves ← f.zipIdx.mapM leaf
             let t ← balance f cap leaves.length leaves
             if t.check cap then some t else none) = some t at h
  cases hs : f.zipIdx.mapM leaf with
  | none => simp [hs] at h
  | some leaves =>
    cases hb : balance f cap leaves.length leaves with
    | none => simp [hs, hb] at h
    | some result =>
      by_cases hc : result.check cap = true
      · have he : result = t := by simpa [hs, hb, hc] using h
        exact he ▸ (balance_rows f cap _ _ result hb).trans (by simpa using rows _ _ hs)
      · simp [hs, hb, hc] at h

def pack (coordinates : List Word) (value : Word) : Word :=
  coordinates.foldr (fun w acc =>
    (acc <<< 1) + if dot (w.log2 + 1) (fun i => value.testBit i) w then 1 else 0) 0

theorem dot_extend (s : Env) (w n : Nat) (h : w < 2 ^ n) (k : Nat) :
    dot (n + k) s w = dot n s w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw : w < 2 ^ (n + k) :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    simp [dot, ih, Nat.testBit_lt_two_pow hw]

theorem dot_short (s : Env) (w n : Nat) (h : w < 2 ^ n) :
    dot (w.log2 + 1) s w = dot n s w := by
  by_cases hz : w = 0
  · simp [hz, dot_zero]
  · have hl : w.log2 < n := (Nat.log2_lt hz).mpr h
    have hw : w < 2 ^ (w.log2 + 1) := (Nat.log2_lt hz).mp (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n = w.log2 + 1 + k := ⟨n - (w.log2 + 1), by omega⟩
    rw [hk, dot_extend s w _ hw]

theorem pack_bit (coordinates : List Word) (value : Word) (i : Nat)
    (hi : i < coordinates.length) :
    (pack coordinates value).testBit i =
      dot (coordinates[i].log2 + 1) (fun j => value.testBit j) coordinates[i] := by
  induction coordinates generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    let b := dot (w.log2 + 1) (fun j => value.testBit j) w
    change ((pack ws value <<< 1) + if b then 1 else 0).testBit i = _
    rw [Nat.shiftLeft_eq]
    have hn : (if b then 1 else 0) < 2 ^ 1 := by cases b <;> decide
    have hbit := Nat.testBit_two_pow_mul_add (pack ws value) hn i
    cases i with
    | zero => cases hb : b <;> simp [hb, b] at hbit ⊢
    | succ i =>
      have hle : i < ws.length := by simpa using hi
      simp only [List.getElem_cons_succ]
      rw [← ih i hle]
      simpa [Nat.mul_comm] using hbit

theorem pack_bound (coords : List Word) (v : Word) : pack coords v < 2 ^ coords.length := by
  induction coords with
  | nil => simp [pack]
  | cons w coords ih =>
    change (pack coords v <<< 1) +
      (if dot (w.log2 + 1) (fun i => v.testBit i) w then 1 else 0) < 2 ^ (coords.length + 1)
    rw [Nat.shiftLeft_eq, Nat.pow_succ]
    change pack coords v * 2 +
      (if dot (w.log2 + 1) (fun i => v.testBit i) w then 1 else 0) < 2 ^ coords.length * 2
    have hn : pack coords v + 1 ≤ 2 ^ coords.length := ih
    have hm := Nat.mul_le_mul_right 2 hn
    rw [Nat.add_mul] at hm
    have hc : (if dot (w.log2 + 1) (fun i => v.testBit i) w then 1 else 0) < 1 * 2 := by
      split <;> decide
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) hm

theorem row_bits_unique (a b width : Nat) (ha : a < 2 ^ width) (hb : b < 2 ^ width)
    (h : ∀ i < width, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · exact h i hi
  · have hw : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hw),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hw)]

def encodeBoundary (n : Nat) (s : Env) (words : List Word) : Word :=
  words.foldr (fun w acc => (acc <<< 1) + if dot n s w then 1 else 0) 0

theorem encodeBoundary_bit (n : Nat) (s : Env) (words : List Word) (i : Nat)
    (hi : i < words.length) :
    (encodeBoundary n s words).testBit i = dot n s words[i] := by
  induction words generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    change ((encodeBoundary n s ws <<< 1) + if dot n s w then 1 else 0).testBit i = _
    rw [Nat.shiftLeft_eq]
    have hn : (if dot n s w then 1 else 0) < 2 ^ 1 := by
      cases dot n s w <;> decide
    have hbit := Nat.testBit_two_pow_mul_add (encodeBoundary n s ws) hn i
    cases i with
    | zero => cases he : dot n s w <;> simp [he] at hbit ⊢
    | succ i =>
      have hle : i < ws.length := by simpa using hi
      simp only [List.getElem_cons_succ]
      rw [← ih i hle]
      simpa [Nat.mul_comm] using hbit

theorem encodeBoundary_lt (n : Nat) (s : Env) (words : List Word) :
    encodeBoundary n s words < 2 ^ words.length := by
  induction words with
  | nil => simp [encodeBoundary]
  | cons w ws ih =>
    change (encodeBoundary n s ws <<< 1) +
      (if dot n s w then 1 else 0) < 2 ^ (ws.length + 1)
    rw [Nat.shiftLeft_eq, Nat.pow_succ]
    have hn : encodeBoundary n s ws + 1 ≤ 2 ^ ws.length := ih
    have hm := Nat.mul_le_mul_right 2 hn
    rw [Nat.add_mul] at hm
    have hc : (if dot n s w then 1 else 0) < 1 * 2 := by
      split <;> decide
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) hm

/-- A dense scan of the finite row domain. This provides a cardinality
    bound independently of the number of candidate derivations. -/
def rowTable (width : Nat) (candidates : List Word) : List Word :=
  (List.range (2 ^ width)).filter (fun value => candidates.contains value)

theorem rowTable_bound (width : Nat) (candidates : List Word) :
    (rowTable width candidates).length ≤ 2 ^ width := by
  simpa [rowTable] using List.length_filter_le
    (p := fun v : Word => candidates.contains v) (l := List.range (2 ^ width))

theorem rowTable_exact (width : Nat) (candidates : List Word) (value : Word) :
    value ∈ rowTable width candidates ↔ value < 2 ^ width ∧ value ∈ candidates := by
  simp [rowTable]

structure Message where
  boundary : List Word
  rows : List Word
  deriving Repr

/-- Exact projections of the satisfying assignments onto the listed forms. -/
def Message.Exact (m : Message) (n : Nat) (f : Formula) : Prop :=
  ∀ row, row ∈ m.rows ↔ row < 2 ^ m.boundary.length ∧
    ∃ s, ModelsAffine n s f ∧
      ∀ i (hi : i < m.boundary.length), row.testBit i = dot n s m.boundary[i]

theorem Message.exact_root (m : Message) (n : Nat) (f : Formula) (h : m.Exact n f) :
    m.rows ≠ [] ↔ ∃ s, ModelsAffine n s f := by
  constructor
  · intro hm
    cases rs : m.rows with
    | nil => contradiction
    | cons r rest => exact (h r).mp (by simp [rs]) |>.2.imp (fun _ h => h.1)
  · rintro ⟨s, hs⟩ hempty
    have hr := (h (encodeBoundary n s m.boundary)).mpr
      ⟨encodeBoundary_lt n s m.boundary, s, hs, encodeBoundary_bit n s m.boundary⟩
    simp [hempty] at hr

theorem modelsAffine_append (n : Nat) (s : Env) (a b : Formula) :
    ModelsAffine n s (a ++ b) ↔ ModelsAffine n s a ∧ ModelsAffine n s b := by
  simp only [ModelsAffine, List.mem_append, or_imp, forall_and]

theorem modelsAffine_congr (n : Nat) (s t : Env) (f : Formula)
    (hw : ∀ r ∈ f, ∀ l ∈ r, dot n s l.1 = dot n t l.1) :
    ModelsAffine n s f ↔ ModelsAffine n t f := by
  constructor
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, by simpa only [formValue, ← hw c hc l hl] using hv⟩
  · intro ht c hc
    obtain ⟨l, hl, hv⟩ := ht c hc
    exact ⟨l, hl, by simpa only [formValue, hw c hc l hl] using hv⟩

theorem form_mem (f : Formula) (r : List Form) (hr : r ∈ f) (l : Form) (hl : l ∈ r)
    (hn : l.1 ≠ 0) : l.1 ∈ forms f := by
  unfold forms
  apply List.mem_eraseDups.mpr
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨l, hl, rfl⟩⟩, by simp [hn]⟩

/-- Agreement on the two child messages suffices to realize the union.
    The resulting witness preserves the complete projected parent row. -/
theorem join_witness (n : Nat) (a b : Formula) (outside : List Word) (s t : Env)
    (ha : ModelsAffine n s a) (hb : ModelsAffine n t b)
    (wa : ∀ r ∈ a, ∀ l ∈ r, l.1 < 2 ^ n)
    (wb : ∀ r ∈ b, ∀ l ∈ r, l.1 < 2 ^ n)
    (hagree : ∀ w ∈ intersection (intersection (forms a) (forms b ++ outside))
        (intersection (forms b) (forms a ++ outside)), dot n s w = dot n t w) :
    ∃ u, ModelsAffine n u (a ++ b) ∧
      (∀ w, InSpan (forms a) w → w < 2 ^ n → dot n u w = dot n s w) ∧
      (∀ w, InSpan (forms b) w → w < 2 ^ n → dot n u w = dot n t w) := by
  obtain ⟨u, hu, hv⟩ := glue_boundary n s t (forms a) (forms b) outside hagree
  have msa : ModelsAffine n u a := by
    apply (modelsAffine_congr n u s a ?_).mpr ha
    intro r hr l hl
    by_cases hn : l.1 = 0
    · simp [hn, dot_zero]
    · exact hu _ (.generator (form_mem a r hr l hl hn)) (wa r hr l hl)
  have msb : ModelsAffine n u b := by
    apply (modelsAffine_congr n u t b ?_).mpr hb
    intro r hr l hl
    by_cases hn : l.1 = 0
    · simp [hn, dot_zero]
    · exact hv _ (.generator (form_mem b r hr l hl hn)) (wb r hr l hl)
  exact ⟨u, (modelsAffine_append n u a b).mpr ⟨msa, msb⟩, hu, hv⟩

private def buildMessage (cut : List Word) (candidates : List Word) : Message :=
  ⟨cut, rowTable cut.length candidates⟩

private def leafEquations (clause : List Form) (v : Word) : List Equation :=
  clause.zipIdx.map fun (l, i) => (l.1, v.testBit i)

private def leafTrue (clause : List Form) (v : Word) : Bool :=
  clause.zipIdx.any fun (l, i) => xor (v.testBit i) l.2

private def leafCandidates (clause : List Form) (cut : List Word) : Except String (List Word) := do
  if clause.length > 3 then throw "Clause width exceeds three"
  let output ← cut.mapM (coordinates (taggedBasis (clause.map Prod.fst)))
  let assignments := List.range (2 ^ clause.length)
  let good := assignments.filter fun value =>
    leafTrue clause value && (equationBasis [] (leafEquations clause value)).isSome
  pure (good.map (pack output))

def compatiblePairs (left right : List Word) (lhs rhs : Word → Word) : List (Word × Word) :=
  left.flatMap fun x => (right.filter fun y => lhs x == rhs y).map fun y => (x, y)

theorem tagged_coordinates_list_complete (words : List Word) (o : List Word)
    (ho : ∀ w ∈ o, InSpan words w) :
    ∃ cs, o.mapM (coordinates (taggedBasis words)) = .ok cs := by
  induction o with
  | nil => exact ⟨[], rfl⟩
  | cons w o ih =>
    obtain ⟨c, hc⟩ := coordinates_complete _ (taggedBasis_echelon words) w
      ((taggedBasis_span words w).mpr (ho w (by simp)))
    obtain ⟨cs, hs⟩ := ih (fun v hm => ho v (List.mem_cons_of_mem _ hm))
    refine ⟨c :: cs, ?_⟩
    rw [List.mapM_cons, hc, hs]
    rfl

private theorem coordinates_list_spec (basis : Basis) (words result : List Word)
    (h : words.mapM (coordinates basis) = .ok result) :
    ∀ w c, (w, c) ∈ words.zip result → coordinates basis w = .ok c := by
  induction words generalizing result with
  | nil => simp
  | cons w rest ih =>
    rw [List.mapM_cons] at h
    cases hw : coordinates basis w with
    | error e =>
      simp only [hw] at h
      cases h
    | ok c =>
      cases hr : rest.mapM (coordinates basis) with
      | error e =>
        simp only [hw, hr] at h
        cases h
      | ok cs =>
        rw [hw, hr] at h
        have he : c :: cs = result := Except.ok.inj h
        subst result
        intro u d hm
        rcases List.mem_cons.mp hm with hz | hm
        · cases hz
          exact hw
        · exact ih _ hr _ _ hm

theorem pack_coordinates_exact (basis : Basis) (n k : Nat) (s : Env)
    (value : Word) (words packed : List Word)
    (hvec : ∀ p ∈ basis, dot n s p.2.vector = dot k (fun i => value.testBit i) p.2.tag)
    (hwords : words.mapM (coordinates basis) = .ok packed)
    (htag : ∀ w ∈ packed, w < 2 ^ k) (hlen : packed.length = words.length) :
    pack packed value = encodeBoundary n s words := by
  apply row_bits_unique _ _ words.length
  · rw [← hlen]; exact pack_bound packed value
  · exact encodeBoundary_lt n s words
  · intro i hi
    have hp : i < packed.length := by omega
    rw [pack_bit packed value i hp, encodeBoundary_bit n s words i hi,
      dot_short _ _ k (htag _ (List.getElem_mem hp))]
    symm
    apply coordinates_exact basis _ _ n k s _ hvec
    apply coordinates_list_spec basis words packed hwords
    have hz : i < (words.zip packed).length := by simp [hlen, hi]
    have hi := List.getElem_mem hz
    simpa only [List.getElem_zip] using hi

theorem taggedBasis_tag_width (words : List Word) :
    ∀ p ∈ taggedBasis words, p.2.tag < 2 ^ words.length := by
  have each (xs : List (Word × Nat)) (b : Basis)
      (hb : ∀ p ∈ b, p.2.tag < 2 ^ words.length)
      (hx : ∀ x ∈ xs, x.2 < words.length) :
      ∀ p ∈ xs.foldl (fun b (w, i) => (insert b ⟨w, coordinate i⟩).1) b,
        p.2.tag < 2 ^ words.length := by
    induction xs generalizing b with
    | nil => exact hb
    | cons x xs ih =>
      exact ih _ (insert_closed b ⟨x.1, coordinate x.2⟩ (fun r => r.tag < 2 ^ words.length)
        (fun _ _ ha hb => Nat.xor_lt_two_pow ha hb) hb (coordinate_lt _ _ (hx _ (by simp)))).1
        (fun x hm => hx x (List.mem_cons_of_mem _ hm))
  exact each words.zipIdx [] (by simp) (fun p hp => by simpa using List.snd_lt_of_mem_zipIdx hp)

theorem coordinates_list_width (basis : Basis) (words out : List Word) (width : Nat)
    (h : words.mapM (coordinates basis) = .ok out)
    (hb : ∀ p ∈ basis, p.2.tag < 2 ^ width) :
    out.length = words.length ∧ ∀ v ∈ out, v < 2 ^ width := by
  induction words generalizing out with
  | nil =>
    have he : ([] : List Word) = out := Except.ok.inj h
    simp [← he]
  | cons w ws ih =>
    rw [List.mapM_cons] at h
    cases hc : coordinates basis w with
    | error e =>
      simp only [hc] at h
      cases h
    | ok v =>
      cases ht : ws.mapM (coordinates basis) with
      | error e =>
        simp only [hc, ht] at h
        cases h
      | ok vs =>
        rw [hc, ht] at h
        have he : v :: vs = out := Except.ok.inj h
        subst out
        have hw := reduce_closed basis ⟨w, 0⟩ (fun r => r.tag < 2 ^ width)
          (fun _ _ ha hb => Nat.xor_lt_two_pow ha hb) hb (Nat.two_pow_pos _)
        have htag : (reduce basis ⟨w, 0⟩).tag = v := by
          by_cases hz : (reduce basis ⟨w, 0⟩).vector = 0
          · simpa [coordinates, hz] using hc
          · simp [coordinates, hz] at hc
        have hh := ih _ ht
        exact ⟨by simp [hh.1], fun o ho => by
          rcases List.mem_cons.mp ho with rfl | ho
          · simpa only [htag] using hw
          · exact hh.2 _ ho⟩

theorem packed_boundary_exact (n : Nat) (s : Env) (base target out : List Word)
    (value : Word) (h : target.mapM (coordinates (taggedBasis base)) = .ok out)
    (ha : ∀ i (hi : i < base.length), value.testBit i = dot n s base[i]) :
    pack out value = encodeBoundary n s target := by
  obtain ⟨hl, hw⟩ := coordinates_list_width _ _ _ _ h (taggedBasis_tag_width base)
  apply pack_coordinates_exact _ _ base.length _ _ _ _ _ h hw hl
  apply taggedBasis_preserves
  intro p hp
  obtain ⟨w, i⟩ := p
  obtain ⟨hi, he⟩ := List.mem_zipIdx' hp
  rw [dot_coordinate, he, ← ha i hi]
  simp [hi]

private theorem combined_row_bits (n : Nat) (s : Env) (a b : List Word) (x y : Word)
    (hx : x < 2 ^ a.length)
    (ha : ∀ i (hi : i < a.length), x.testBit i = dot n s a[i])
    (hb : ∀ i (hi : i < b.length), y.testBit i = dot n s b[i]) :
    ∀ i (hi : i < (a ++ b).length),
      (x ||| (y <<< a.length)).testBit i = dot n s (a ++ b)[i] := by
  intro i hi
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < a.length
  · have hnot : ¬ a.length ≤ i := by omega
    rw [List.getElem_append_left h]
    simp [hnot, ha i h]
  · have hge : a.length ≤ i := by omega
    have hix : i - a.length < b.length := by simp at hi; omega
    have hz := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
    simp [List.getElem_append_right hge, hz, hge, hb _ hix]

theorem compatiblePairs_exact (left right : List Word) (lhs rhs : Word → Word) (x y : Word) :
    (x, y) ∈ compatiblePairs left right lhs rhs ↔ x ∈ left ∧ y ∈ right ∧ lhs x = rhs y := by
  simp [compatiblePairs, and_assoc, and_comm, and_left_comm]

theorem compatiblePairs_bound (left right : List Word) (lhs rhs : Word → Word) :
    (compatiblePairs left right lhs rhs).length ≤ left.length * right.length := by
  induction left with
  | nil => simp [compatiblePairs]
  | cons a left ih =>
    simp only [compatiblePairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul] at *
    have h := List.length_filter_le (p := fun y => lhs a == rhs y) (l := right)
    omega

def joinCandidates (a b : Message) (cut : List Word) : Except String (List Word) := do
  let common := intersection a.boundary b.boundary
  let lhs ← common.mapM (coordinates (taggedBasis a.boundary))
  let rhs ← common.mapM (coordinates (taggedBasis b.boundary))
  let output ← cut.mapM (coordinates (taggedBasis (a.boundary ++ b.boundary)))
  let pairs := compatiblePairs a.rows b.rows (pack lhs) (pack rhs)
  pure (pairs.map fun (x, y) => pack output (x ||| (y <<< a.boundary.length)))

private theorem leafEquations_bits (n : Nat) (s : Env) (clause : List Form) (v : Word) :
    (∀ e ∈ leafEquations clause v, Satisfies n s e) ↔
      ∀ i (hi : i < (clause.map Prod.fst).length),
        v.testBit i = dot n s (clause.map Prod.fst)[i] := by
  constructor
  · intro h i hi
    have hcl : i < clause.length := by simpa using hi
    have hiz : i < clause.zipIdx.length := by simpa using hcl
    have hm : (clause[i]'hcl, i) ∈ clause.zipIdx := by
      have hm := List.getElem_mem hiz
      simpa [List.getElem_zipIdx] using hm
    have hs := h _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
    simpa [Satisfies, List.getElem_map] using hs.symm
  · intro h e he
    obtain ⟨⟨l, i⟩, hm, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi, hl⟩ := List.mem_zipIdx' hm
    have hv := h i (by simpa using hi)
    simp only [List.getElem_map] at hv
    simpa [Satisfies, hl] using hv.symm

private theorem leafTrue_exact (n : Nat) (s : Env) (clause : List Form) (v : Word)
    (h : ∀ e ∈ leafEquations clause v, Satisfies n s e) :
    leafTrue clause v = true ↔ HoldsRow n s clause := by
  simp only [leafTrue, List.any_eq_true]
  constructor
  · rintro ⟨⟨l, i⟩, hm, hbit⟩
    have hv : dot n s l.1 = v.testBit i := h _ (List.mem_map.mpr ⟨(l, i), hm, rfl⟩)
    exact ⟨l, List.fst_mem_of_mem_zipIdx hm, by simpa only [formValue, hv] using hbit⟩
  · rintro ⟨l, hm, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hiz : i < clause.zipIdx.length := by simpa using hi
    have hzip : (clause[i], i) ∈ clause.zipIdx := by
      simpa [List.getElem_zipIdx] using List.getElem_mem hiz
    have hval : dot n s clause[i].1 = v.testBit i :=
      h _ (List.mem_map.mpr ⟨_, hzip, rfl⟩)
    exact ⟨_, hzip, by simpa only [formValue, hval] using hv⟩

theorem leafCandidates_exact (n : Nat) (clause : List Form) (cut : List Word)
    (hlen : clause.length ≤ 3)
    (width : ∀ l ∈ clause, l.1 < 2 ^ n)
    (hcut : ∀ w ∈ cut, InSpan (clause.map Prod.fst) w) :
    ∃ cs, leafCandidates clause cut = .ok cs ∧ (buildMessage cut cs).Exact n [clause] := by
  let words := clause.map Prod.fst
  obtain ⟨out, ho⟩ := tagged_coordinates_list_complete words cut hcut
  let good := (List.range (2 ^ clause.length)).filter fun v =>
    leafTrue clause v && (equationBasis [] (leafEquations clause v)).isSome
  refine ⟨good.map (pack out), ?_, ?_⟩
  · have hn : ¬ 3 < clause.length := by omega
    simp only [leafCandidates, hn, if_false, words] at *
    rw [ho]
    rfl
  have bits (v : Word) : ∀ e ∈ leafEquations clause v, e.1 < 2 ^ n := by
    intro e he
    obtain ⟨⟨l, i⟩, hm, rfl⟩ := List.mem_map.mp he
    exact width l (List.fst_mem_of_mem_zipIdx hm)
  intro row
  change row ∈ rowTable cut.length (good.map (pack out)) ↔
    row < 2 ^ cut.length ∧ ∃ s, ModelsAffine n s [clause] ∧
      ∀ i (hi : i < cut.length), row.testBit i = dot n s cut[i]
  rw [rowTable_exact]
  constructor
  · rintro ⟨hrow, hm⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hg := (List.mem_filter.mp hv).2
    simp only [Bool.and_eq_true] at hg
    obtain ⟨s, hs⟩ := (equationBasis_consistent n (leafEquations clause v) (bits v)).mp hg.2
    have htrue := (leafTrue_exact n s clause v hs).mp hg.1
    have hpack := packed_boundary_exact n s words cut out v ho ((leafEquations_bits n s clause v).mp hs)
    refine ⟨hrow, s, ?_, ?_⟩
    · intro c hc
      have he : c = clause := by simpa using hc
      exact he.symm ▸ htrue
    · rw [hpack]
      exact encodeBoundary_bit n s cut
  · rintro ⟨hrow, s, hs, hbit⟩
    let v := encodeBoundary n s words
    have hword := encodeBoundary_bit n s words
    have hv := (leafEquations_bits n s clause v).mpr hword
    have hg : v ∈ good := by
      apply List.mem_filter.mpr
      constructor
      · apply List.mem_range.mpr
        simpa [words] using encodeBoundary_lt n s words
      · have hl := (leafTrue_exact n s clause v hv).mpr (hs clause (by simp))
        have hc := (equationBasis_consistent n (leafEquations clause v) (bits v)).mpr ⟨s, hv⟩
        simp [hl, hc]
    refine ⟨hrow, List.mem_map.mpr ⟨v, hg, ?_⟩⟩
    rw [packed_boundary_exact n s words cut out v ho hword]
    exact row_bits_unique _ _ _ (encodeBoundary_lt n s cut) hrow
      (fun i hi => (encodeBoundary_bit n s cut i hi).trans (hbit i hi).symm)

theorem join_candidates_exist (a b : Message) (cut : List Word)
    (hc : ∀ w ∈ cut, InSpan (a.boundary ++ b.boundary) w) :
    ∃ cs, joinCandidates a b cut = .ok cs := by
  let common := intersection a.boundary b.boundary
  obtain ⟨lhs, hl⟩ := tagged_coordinates_list_complete a.boundary common
    (fun w hm => (intersection_sound _ _ _ (.generator hm)).1)
  obtain ⟨rhs, hr⟩ := tagged_coordinates_list_complete b.boundary common
    (fun w hm => (intersection_sound _ _ _ (.generator hm)).2)
  obtain ⟨out, ho⟩ := tagged_coordinates_list_complete (a.boundary ++ b.boundary) cut hc
  simp only [common] at hl hr
  refine ⟨(compatiblePairs a.rows b.rows (pack lhs) (pack rhs)).map
    (fun (x, y) => pack out (x ||| (y <<< a.boundary.length))), ?_⟩
  simp only [joinCandidates, hl, hr, ho]
  rfl

theorem joinCandidates_exact (n : Nat) (a b : Message) (fa fb : Formula) (outside cut : List Word)
    (ha : a.Exact n fa) (hb : b.Exact n fb)
    (ba : ∀ w, InSpan a.boundary w ↔ InSpan (intersection (forms fa) (forms fb ++ outside)) w)
    (bb : ∀ w, InSpan b.boundary w ↔ InSpan (intersection (forms fb) (forms fa ++ outside)) w)
    (wa : ∀ r ∈ fa, ∀ l ∈ r, l.1 < 2 ^ n)
    (wb : ∀ r ∈ fb, ∀ l ∈ r, l.1 < 2 ^ n)
    (hcut : ∀ w ∈ cut, InSpan (intersection (forms fa ++ forms fb) outside) w) :
    ∃ candidates, joinCandidates a b cut = .ok candidates ∧
      (buildMessage cut candidates).Exact n (fa ++ fb) := by
  let common := intersection a.boundary b.boundary
  obtain ⟨lhs, hl⟩ := tagged_coordinates_list_complete a.boundary common
    (fun w hm => (intersection_sound _ _ _ (.generator hm)).1)
  obtain ⟨rhs, hr⟩ := tagged_coordinates_list_complete b.boundary common
    (fun w hm => (intersection_sound _ _ _ (.generator hm)).2)
  have spanOut (w : Word) (hm : w ∈ cut) : InSpan (a.boundary ++ b.boundary) w := by
    apply (span_intersection_split _ _ _ w (hcut w hm)).subst
    intro v hv
    rcases List.mem_append.mp hv with hl | hr
    · exact ((ba v).mpr (.generator hl)).mono (fun _ hm => List.mem_append_left _ hm)
    · exact ((bb v).mpr (.generator hr)).mono (fun _ hm => List.mem_append_right _ hm)
  obtain ⟨out, ho⟩ := tagged_coordinates_list_complete (a.boundary ++ b.boundary) cut spanOut
  let pairs := compatiblePairs a.rows b.rows (pack lhs) (pack rhs)
  let project (p : Word × Word) := pack out (p.1 ||| (p.2 <<< a.boundary.length))
  refine ⟨pairs.map project, ?_, ?_⟩
  · change joinCandidates a b cut = _
    simp only [common] at hl hr
    simp only [joinCandidates, hl, hr, ho]
    rfl
  have smallA (w : Word) (hm : w ∈ a.boundary) : w < 2 ^ n := by
    have hspan := (intersection_sound _ _ w ((ba w).mp (.generator hm))).1
    clear hm
    have hsmall : ∀ v ∈ forms fa, v < 2 ^ n := by
      intro v hv
      unfold forms at hv
      have hm := (List.mem_filter.mp (List.mem_eraseDups.mp hv)).1
      obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hm
      obtain ⟨l, hmem, rfl⟩ := List.mem_map.mp hl
      exact wa r hr l hmem
    induction hspan with
    | zero => exact Nat.two_pow_pos n
    | generator h => exact hsmall _ h
    | add _ _ hx hy => exact Nat.xor_lt_two_pow hx hy
  have smallB (w : Word) (hm : w ∈ b.boundary) : w < 2 ^ n := by
    have hspan := (intersection_sound _ _ w ((bb w).mp (.generator hm))).1
    clear hm
    have hsmall : ∀ v ∈ forms fb, v < 2 ^ n := by
      intro v hv
      unfold forms at hv
      have hm := (List.mem_filter.mp (List.mem_eraseDups.mp hv)).1
      obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hm
      obtain ⟨l, hmem, rfl⟩ := List.mem_map.mp hl
      exact wb r hr l hmem
    induction hspan with
    | zero => exact Nat.two_pow_pos n
    | generator h => exact hsmall _ h
    | add _ _ hx hy => exact Nat.xor_lt_two_pow hx hy
  intro row
  change row ∈ rowTable cut.length (pairs.map project) ↔
    row < 2 ^ cut.length ∧ ∃ s, ModelsAffine n s (fa ++ fb) ∧
      ∀ i (hi : i < cut.length), row.testBit i = dot n s cut[i]
  rw [rowTable_exact]
  constructor
  · rintro ⟨hbound, hrow⟩
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨hx, hy, hk⟩ := (compatiblePairs_exact _ _ _ _ _ _).mp hp
    obtain ⟨xb, s, hs, hxbit⟩ := (ha x).mp hx
    obtain ⟨_, t, ht, hybit⟩ := (hb y).mp hy
    rw [packed_boundary_exact n s a.boundary common lhs x hl hxbit,
      packed_boundary_exact n t b.boundary common rhs y hr hybit] at hk
    have agree (w : Word) (hm : w ∈ common) : dot n s w = dot n t w := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      have he := congrArg (fun w => w.testBit i) hk
      rw [encodeBoundary_bit n s common i hi, encodeBoundary_bit n t common i hi] at he
      exact he
    have agreeWitness (w : Word) (hm : w ∈ intersection
        (intersection (forms fa) (forms fb ++ outside))
        (intersection (forms fb) (forms fa ++ outside))) : dot n s w = dot n t w := by
      have hw := intersection_sound _ _ _ (.generator hm)
      exact dot_congr_span n s t common agree
        (intersection_complete _ _ _ ((ba _).mpr hw.1) ((bb _).mpr hw.2))
    obtain ⟨u, hu, ul, ur⟩ := join_witness n fa fb outside s t hs ht wa wb agreeWitness
    have hxa (i : Nat) (hi : i < a.boundary.length) : x.testBit i = dot n u a.boundary[i] := by
      have hm : a.boundary[i] ∈ a.boundary := List.getElem_mem hi
      exact (hxbit i hi).trans
        (ul _ (intersection_sound _ _ _ ((ba _).mp (.generator hm))).1 (smallA _ hm)).symm
    have hyb (i : Nat) (hi : i < b.boundary.length) : y.testBit i = dot n u b.boundary[i] := by
      have hm : b.boundary[i] ∈ b.boundary := List.getElem_mem hi
      exact (hybit i hi).trans
        (ur _ (intersection_sound _ _ _ ((bb _).mp (.generator hm))).1 (smallB _ hm)).symm
    refine ⟨hbound, u, hu, ?_⟩
    intro i hi
    change (pack out (x ||| (y <<< a.boundary.length))).testBit i = _
    rw [packed_boundary_exact n u _ _ _ _ ho (combined_row_bits n u _ _ _ _ xb hxa hyb)]
    exact encodeBoundary_bit n u cut i hi
  · rintro ⟨hbound, s, hs, hbit⟩
    let x := encodeBoundary n s a.boundary
    let y := encodeBoundary n s b.boundary
    have hx := encodeBoundary_bit n s a.boundary
    have hy := encodeBoundary_bit n s b.boundary
    obtain ⟨hs1, hs2⟩ := (modelsAffine_append n s fa fb).mp hs
    have xm := (ha x).mpr ⟨encodeBoundary_lt n s _, s, hs1, hx⟩
    have ym := (hb y).mpr ⟨encodeBoundary_lt n s _, s, hs2, hy⟩
    have ph : (x, y) ∈ pairs := (compatiblePairs_exact _ _ _ _ _ _).mpr
      ⟨xm, ym, by rw [packed_boundary_exact n s _ _ _ _ hl hx,
        packed_boundary_exact n s _ _ _ _ hr hy]⟩
    refine ⟨hbound, List.mem_map.mpr ⟨(x, y), ph, ?_⟩⟩
    change pack out (x ||| (y <<< a.boundary.length)) = row
    rw [packed_boundary_exact n s _ _ _ _ ho
      (combined_row_bits n s _ _ _ _ (encodeBoundary_lt n s _) hx hy)]
    exact row_bits_unique _ _ _ (encodeBoundary_lt n s cut) hbound
      (fun i hi => (encodeBoundary_bit n s cut i hi).trans (hbit i hi).symm)

private def finish (cut : List Word) (candidates : Except String (List Word)) :
    Except String Message :=
  match candidates with
  | .error err => .error err
  | .ok rows => .ok (buildMessage cut rows)

def evaluateQuotient : QuotientTree → Except String Message
  | .leaf row cut => finish cut (leafCandidates row cut)
  | .join a b cut => finish cut (do
    let ma ← evaluateQuotient a
    let mb ← evaluateQuotient b
    joinCandidates ma mb cut)

def QuotientTree.cut : QuotientTree → List Word
  | .leaf _ cut | .join _ _ cut => cut

theorem forms_append_span (a b : Formula) (w : Word) :
    InSpan (forms (a ++ b)) w ↔ InSpan (forms a ++ forms b) w := by
  have each (f : Formula) (v : Word) : v ∈ forms f ↔
      ∃ r ∈ f, ∃ l ∈ r, l.1 = v ∧ v ≠ 0 := by
    constructor
    · intro h
      obtain ⟨hv, hn⟩ := List.mem_filter.mp (List.mem_eraseDups.mp h)
      obtain ⟨r, hr, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨l, hl, he⟩ := List.mem_map.mp hv
      exact ⟨r, hr, l, hl, he, by simpa using hn⟩
    · rintro ⟨r, hr, l, hl, he, hn⟩
      exact List.mem_eraseDups.mpr (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨l, hl, he⟩⟩, by simp [hn]⟩)
  have he (v : Word) : v ∈ forms (a ++ b) ↔ v ∈ forms a ++ forms b := by
    constructor
    · intro h
      obtain ⟨r, hr, l, hl, hv, hn⟩ := (each _ _).mp h
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ ((each _ _).mpr ⟨r, hr, l, hl, hv, hn⟩)
      · exact List.mem_append_right _ ((each _ _).mpr ⟨r, hr, l, hl, hv, hn⟩)
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨r, hr, l, hl, hv, hn⟩ := (each _ _).mp h
        exact (each _ _).mpr ⟨r, List.mem_append_left _ hr, l, hl, hv, hn⟩
      · obtain ⟨r, hr, l, hl, hv, hn⟩ := (each _ _).mp h
        exact (each _ _).mpr ⟨r, List.mem_append_right _ hr, l, hl, hv, hn⟩
  exact ⟨fun h => h.mono (fun v => (he v).mp), fun h => h.mono (fun v => (he v).mpr)⟩

inductive QuotientTree.Valid (n : Nat) : QuotientTree → Formula → List Word → Prop where
  | leaf (clause : List Form) (outside cut : List Word)
      (hne : clause.length ≤ 3) (width : ∀ l ∈ clause, l.1 < 2 ^ n)
      (hcut : ∀ w, InSpan cut w ↔ InSpan (intersection (forms [clause]) outside) w) :
      Valid n (.leaf clause cut) [clause] outside
  | join {a b : QuotientTree} {fa fb : Formula} (outside cut : List Word)
      (ha : Valid n a fa (forms fb ++ outside))
      (hb : Valid n b fb (forms fa ++ outside))
      (hcut : ∀ w, InSpan cut w ↔ InSpan (intersection (forms fa ++ forms fb) outside) w) :
      Valid n (.join a b cut) (fa ++ fb) outside

theorem QuotientTree.Valid.width {n : Nat} {t : QuotientTree} {f : Formula} {outside : List Word}
    (h : t.Valid n f outside) : ∀ r ∈ f, ∀ l ∈ r, l.1 < 2 ^ n := by
  induction h with
  | leaf clause out cut hsize hwidth hcut =>
    intro r hr
    have he : r = clause := by simpa using hr
    exact he.symm ▸ hwidth
  | join out cut ha hb hcut ia ib =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ia r hr
    · exact ib r hr

/-- Every boundary is specified by the leaves below its tree node and the
    complementary exterior. These equalities are the planner invariant. -/
theorem QuotientTree.Valid.cut_span {n : Nat} {t : QuotientTree} {f : Formula} {outside : List Word}
    (h : t.Valid n f outside) (w : Word) :
    InSpan t.cut w ↔ InSpan (forms f) w ∧ InSpan outside w := by
  cases h with
  | leaf clause out cut hsize hwidth hcut =>
    exact (hcut w).trans (intersection_exact _ _ _)
  | join out cut ha hb hcut =>
    rw [QuotientTree.cut, hcut, intersection_exact, forms_append_span]

theorem QuotientTree.Valid.evaluate_exact {n : Nat} {t : QuotientTree}
    {f : Formula} {outside : List Word} (h : t.Valid n f outside) :
    ∃ m, evaluateQuotient t = .ok m ∧ m.boundary = t.cut ∧ m.Exact n f := by
  induction h with
  | leaf clause out cut hsize hwidth hcut =>
    obtain ⟨cs, he, hm⟩ := leafCandidates_exact n clause cut hsize hwidth (by
      intro w hw
      exact ((intersection_sound _ _ _ ((hcut w).mp (.generator hw))).1).mono (by
        intro v hv
        simpa using (List.mem_filter.mp (List.mem_eraseDups.mp hv)).1))
    refine ⟨buildMessage cut cs, ?_, rfl, hm⟩
    change finish cut (leafCandidates clause cut) = _
    rw [he]
    rfl
  | @join a b fa fb out cut ha hb hcut ia ib =>
    obtain ⟨ma, hea, hba, hma⟩ := ia
    obtain ⟨mb, heb, hbb, hmb⟩ := ib
    obtain ⟨cs, he, hm⟩ := joinCandidates_exact n ma mb fa fb out cut hma hmb
      (fun w => by rw [hba, ha.cut_span, intersection_exact])
      (fun w => by rw [hbb, hb.cut_span, intersection_exact])
      ha.width hb.width (fun w hw => (hcut w).mp (.generator hw))
    refine ⟨buildMessage cut cs, ?_, rfl, hm⟩
    simp only [evaluateQuotient, hea, heb]
    change finish cut (joinCandidates ma mb cut) = _
    rw [he]
    rfl

def spanIncludes (a b : List Word) : Bool :=
  let basis := spanBasis b
  a.all fun v => (reduce basis ⟨v, 0⟩).vector == 0

private theorem spanIncludes_exact (a b : List Word) :
    spanIncludes a b = true ↔ ∀ w, InSpan a w → InSpan b w := by
  constructor
  · intro h w hw
    apply hw.subst
    intro v hm
    have hz : (reduce (spanBasis b) ⟨v, 0⟩).vector = 0 := by
      simpa using List.all_eq_true.mp h v hm
    exact (spanBasis_exact b v).mp (reduced_zero_in_span _ _ hz)
  · intro h
    apply List.all_eq_true.mpr
    intro v hv
    have hz := reduce_on_span (spanBasis b) (spanBasis_echelon b) v
      ((spanBasis_exact b v).mpr (h _ (.generator hv)))
    simp [hz]

def spanEqual (a b : List Word) : Bool := spanIncludes a b && spanIncludes b a

private theorem spanEqual_exact (a b : List Word) :
    spanEqual a b = true ↔ ∀ w, InSpan a w ↔ InSpan b w := by
  simp only [spanEqual, Bool.and_eq_true, spanIncludes_exact]
  exact ⟨fun h w => ⟨h.1 w, h.2 w⟩, fun h => ⟨fun w => (h w).mp, fun w => (h w).mpr⟩⟩

def QuotientTree.validate (n : Nat) (exterior : List Word) : QuotientTree → Bool
  | .leaf clause cut =>
    decide (clause.length ≤ 3) && clause.all (fun l => l.1 < 2 ^ n) &&
      spanEqual cut (intersection (forms [clause]) exterior)
  | .join a b cut =>
    let fa := forms a.formula
    let fb := forms b.formula
    spanEqual cut (intersection (fa ++ fb) exterior) &&
      a.validate n (fb ++ exterior) && b.validate n (fa ++ exterior)

theorem QuotientTree.validate_sound (t : QuotientTree) (n : Nat) (exterior : List Word)
    (h : t.validate n exterior = true) : t.Valid n t.formula exterior := by
  induction t generalizing exterior with
  | leaf clause cut =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .leaf clause exterior cut h.1.1 (by simpa using h.1.2)
      ((spanEqual_exact _ _).mp h.2)
  | join a b cut ia ib =>
    simp only [validate, Bool.and_eq_true] at h
    exact .join exterior cut (ia _ h.1.2) (ib _ h.2) ((spanEqual_exact _ _).mp h.1.1)

def decideQuotient (n : Nat) (f : Formula) (t : QuotientTree) : Except String Bool :=
  if t.formula == f && t.validate n [] then
    match evaluateQuotient t with
    | .error err => .error err
    | .ok m => .ok (!m.rows.isEmpty)
  else .error "Invalid quotient plan"

theorem decideQuotient_exact (n : Nat) (f : Formula) (t : QuotientTree) (b : Bool)
    (h : decideQuotient n f t = .ok b) :
    b = true ↔ ∃ s, ModelsAffine n s f := by
  by_cases ht : (t.formula == f && t.validate n []) = true
  · have hf : t.formula = f := by simpa using (Bool.and_eq_true_iff.mp ht).1
    have hv : t.validate n [] = true := (Bool.and_eq_true_iff.mp ht).2
    obtain ⟨m, hm, _, hex⟩ := (t.validate_sound n [] hv).evaluate_exact
    unfold decideQuotient at h
    rw [if_pos ht, hm] at h
    have hb : (!m.rows.isEmpty) = b := Except.ok.inj h
    rw [← hb, ← hf, ← m.exact_root n t.formula hex]
    cases m.rows <;> simp
  · unfold decideQuotient at h
    rw [if_neg ht] at h
    cases h

theorem decideQuotient_total (n : Nat) (t : QuotientTree) (h : t.validate n [] = true) :
    ∃ b, decideQuotient n t.formula t = .ok b ∧
      (b = true ↔ ∃ s, ModelsAffine n s t.formula) := by
  obtain ⟨m, hm, _, _⟩ := (t.validate_sound n [] h).evaluate_exact
  have he : decideQuotient n t.formula t = .ok (!m.rows.isEmpty) := by
    simp [decideQuotient, h, hm]
  exact ⟨_, he, decideQuotient_exact _ _ _ _ he⟩

theorem evaluate_rows_bound (t : QuotientTree) (m : Message) (h : evaluateQuotient t = .ok m) :
    m.boundary = t.cut ∧ m.rows.length ≤ 2 ^ t.cut.length := by
  have hf (cut : List Word) (candidates : Except String (List Word))
      (he : finish cut candidates = .ok m) :
      m.boundary = cut ∧ m.rows.length ≤ 2 ^ cut.length := by
    cases candidates with
    | error e => cases he
    | ok rows =>
      have hm : buildMessage cut rows = m := Except.ok.inj he
      subst m
      exact ⟨rfl, rowTable_bound _ _⟩
  cases t with
  | leaf clause cut => exact hf cut _ h
  | join a b cut => exact hf cut _ h

theorem planQuotient_nodes (f : Formula) (cap : Nat) (t : QuotientTree)
    (h : planQuotient f cap = some t) : t.nodes + 1 = 2 * f.length := by
  rw [t.nodes_eq, planQuotient_formula _ _ _ h]

private theorem leafCandidates_bound (clause : List Form) (cut cs : List Word)
    (h : leafCandidates clause cut = .ok cs) : cs.length ≤ 8 := by
  by_cases hw : clause.length > 3
  · simp [leafCandidates, hw, bind, Except.bind, throw] at h
  · cases hc : cut.mapM (coordinates (taggedBasis (clause.map Prod.fst))) with
    | error e => simp [leafCandidates, hw, hc, bind, Except.bind, pure, Except.pure] at h
    | ok output =>
      simp [leafCandidates, hw, hc, bind, Except.bind, pure, Except.pure] at h
      rw [← h, List.length_map]
      have hb := List.length_filter_le
        (p := fun value => leafTrue clause value && (equationBasis [] (leafEquations clause value)).isSome)
        (l := List.range (2 ^ clause.length))
      rw [List.length_range] at hb
      exact Nat.le_trans hb (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hw))

private theorem joinCandidates_bound (a b : Message) (cut cs : List Word)
    (h : joinCandidates a b cut = .ok cs) : cs.length ≤ a.rows.length * b.rows.length := by
  let common := intersection a.boundary b.boundary
  change (do let lhs ← common.mapM (coordinates (taggedBasis a.boundary))
             let rhs ← common.mapM (coordinates (taggedBasis b.boundary))
             let output ← cut.mapM (coordinates (taggedBasis (a.boundary ++ b.boundary)))
             pure ((compatiblePairs a.rows b.rows (pack lhs) (pack rhs)).map
               (fun (x, y) => pack output (x ||| (y <<< a.boundary.length))))) = .ok cs at h
  cases hl : common.mapM (coordinates (taggedBasis a.boundary)) with
  | error msg => simp [hl, bind, Except.bind] at h
  | ok lhs =>
    cases hr : common.mapM (coordinates (taggedBasis b.boundary)) with
    | error msg => simp [hl, hr, bind, Except.bind] at h
    | ok rhs =>
      cases ho : cut.mapM (coordinates (taggedBasis (a.boundary ++ b.boundary))) with
      | error msg => simp [hl, hr, ho, bind, Except.bind] at h
      | ok out =>
        simp [hl, hr, ho, bind, Except.bind] at h
        have he := Except.ok.inj (ε := String) h
        rw [← he, List.length_map]
        exact compatiblePairs_bound _ _ _ _

def containsComparisons (w : Word) : List Word → Nat
  | [] => 0
  | x :: xs => if x == w then 1 else 1 + containsComparisons w xs

theorem containsComparisons_le (w : Word) (xs : List Word) :
    containsComparisons w xs ≤ xs.length := by
  induction xs with
  | nil => simp [containsComparisons]
  | cons x xs ih =>
    simp only [containsComparisons, List.length_cons]
    split <;> omega

def tableComparisons (width : Nat) (candidates : List Word) : Nat :=
  ((List.range (2 ^ width)).map (containsComparisons · candidates)).sum

theorem tableComparisons_le (width : Nat) (candidates : List Word) :
    tableComparisons width candidates ≤ 2 ^ width * candidates.length := by
  have h (ws : List Word) :
      (ws.map (containsComparisons · candidates)).sum ≤ ws.length * candidates.length := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have hw := containsComparisons_le w candidates
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simpa [tableComparisons] using h (List.range (2 ^ width))

private def finishCounted (cut : List Word) (candidates : Except String (List Word)) :
    Except String Message × Nat :=
  (finish cut candidates, match candidates with
    | .error _ => 0
    | .ok rows => tableComparisons cut.length rows)

/-- Counts row comparisons in the evaluation, including work before an
    error. For joins we charge a full Cartesian scan even if coordinate
    lookup fails before that scan. This excludes key construction. -/
def evaluateQuotientCounted : QuotientTree → Except String Message × Nat
  | .leaf row cut => finishCounted cut (leafCandidates row cut)
  | .join a b cut =>
    let (ra, ca) := evaluateQuotientCounted a
    match ra with
    | .error msg => (.error msg, ca)
    | .ok ma =>
      let (rb, cb) := evaluateQuotientCounted b
      match rb with
      | .error msg => (.error msg, ca + cb)
      | .ok mb =>
        let (result, cc) := finishCounted cut (joinCandidates ma mb cut)
        (result, ca + cb + ma.rows.length * mb.rows.length + cc)

theorem evaluateQuotientCounted_result (t : QuotientTree) :
    (evaluateQuotientCounted t).1 = evaluateQuotient t := by
  induction t with
  | leaf => rfl
  | join a b cut ia ib =>
    cases ha : evaluateQuotientCounted a with
    | mk ra ca =>
      cases hb : evaluateQuotientCounted b with
      | mk rb cb =>
        cases ra <;> cases rb <;>
          simp [evaluateQuotientCounted, evaluateQuotient, finishCounted, finish, ha, hb,
            ← ia, ← ib, bind, Except.bind]

private theorem finishCounted_bound (cut : List Word) (candidates : Except String (List Word))
    (n : Nat) (h : ∀ cs, candidates = .ok cs → cs.length ≤ n) :
    (finishCounted cut candidates).2 ≤ 2 ^ cut.length * n := by
  cases candidates with
  | error => simp [finishCounted]
  | ok rows => exact Nat.le_trans (tableComparisons_le _ _) (Nat.mul_le_mul_left _ (h _ rfl))

def QuotientTree.scanLimit : QuotientTree → Nat
  | .leaf _ cut => 8 * 2 ^ cut.length
  | .join a b cut =>
    let pairs := 2 ^ a.cut.length * 2 ^ b.cut.length
    a.scanLimit + b.scanLimit + pairs + 2 ^ cut.length * pairs

theorem evaluateQuotientCounted_le (t : QuotientTree) :
    (evaluateQuotientCounted t).2 ≤ t.scanLimit := by
  induction t with
  | leaf clause cut =>
    simpa [evaluateQuotientCounted, QuotientTree.scanLimit, Nat.mul_comm] using
      finishCounted_bound cut (leafCandidates clause cut) 8 (leafCandidates_bound clause cut)
  | join a b cut ia ib =>
    cases ha : evaluateQuotientCounted a with
    | mk ra ca =>
      cases hb : evaluateQuotientCounted b with
      | mk rb cb =>
        simp only [ha, hb] at ia ib
        cases ra with
        | error msg =>
          simp only [evaluateQuotientCounted, ha, QuotientTree.scanLimit]
          omega
        | ok ma =>
          cases rb with
          | error msg =>
            simp only [evaluateQuotientCounted, ha, hb, QuotientTree.scanLimit]
            omega
          | ok mb =>
            have hma : evaluateQuotient a = .ok ma := by
              rw [← evaluateQuotientCounted_result, ha]
            have hmb : evaluateQuotient b = .ok mb := by
              rw [← evaluateQuotientCounted_result, hb]
            have hp := Nat.mul_le_mul (evaluate_rows_bound _ _ hma).2 (evaluate_rows_bound _ _ hmb).2
            have hc := finishCounted_bound cut (joinCandidates ma mb cut)
              (ma.rows.length * mb.rows.length) (joinCandidates_bound ma mb cut)
            have hq := Nat.mul_le_mul_left (2 ^ cut.length) hp
            simp only [evaluateQuotientCounted, ha, hb, QuotientTree.scanLimit]
            omega


private def quotientLeavesCounted (f : Formula) (cap : Nat) :
    List (List Form × Nat) → Option (List Group) × Nat
  | [] => (some [], 0)
  | (row, i) :: rest =>
    let cut := groupBoundary f i 1
    if cut.length > cap then (none, 1)
    else
      let tail := quotientLeavesCounted f cap rest
      (tail.1.map (⟨i, 1, .leaf row cut⟩ :: ·), tail.2 + 1)

private theorem quotientLeavesCounted_result (f : Formula) (cap : Nat) (xs : List (List Form × Nat)) :
    (quotientLeavesCounted f cap xs).1 = xs.mapM (fun (row, i) =>
      let cut := groupBoundary f i 1
      if cut.length > cap then none else some (⟨i, 1, .leaf row cut⟩ : Group)) := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨row, i⟩
    by_cases h : (groupBoundary f i 1).length > cap
    · simp [quotientLeavesCounted, h, bind, Option.bind]
    · simp [quotientLeavesCounted, h, ih, bind, Option.bind]
      cases rest.mapM (fun (row, i) =>
        let cut := groupBoundary f i 1
        if cut.length > cap then none else some (⟨i, 1, .leaf row cut⟩ : Group)) <;> rfl

private theorem quotientLeavesCounted_le (f : Formula) (cap : Nat) (xs : List (List Form × Nat)) :
    (quotientLeavesCounted f cap xs).2 ≤ xs.length ∧
      ∀ out, (quotientLeavesCounted f cap xs).1 = some out → out.length = xs.length := by
  induction xs with
  | nil => simp [quotientLeavesCounted]
  | cons head rest ih =>
    rcases head with ⟨row, i⟩
    by_cases h : (groupBoundary f i 1).length > cap
    · simp [quotientLeavesCounted, h]
    · simp only [quotientLeavesCounted, h, if_false, List.length_cons]
      refine ⟨by have := ih.1; omega, ?_⟩
      intro out hout
      cases he : (quotientLeavesCounted f cap rest).1 with
      | none => simp [he] at hout
      | some tail =>
        simp only [he, Option.map_some, Option.some.injEq] at hout
        rw [← hout, List.length_cons, ih.2 tail he]

private def pairGroupsCounted (f : Formula) (cap : Nat) : List Group → Option (List Group) × Nat
  | a :: b :: rest =>
    let cut := groupBoundary f a.start (a.count + b.count)
    if cut.length > cap then (none, 1)
    else
      let tail := pairGroupsCounted f cap rest
      (tail.1.map (⟨a.start, a.count + b.count, .join a.tree b.tree cut⟩ :: ·), tail.2 + 1)
  | rest => (some rest, 0)


private theorem pairGroupsCounted_result (f : Formula) (cap : Nat) (xs : List Group) :
    (pairGroupsCounted f cap xs).1 = pairGroups f cap xs := by
  induction xs using pairGroupsCounted.induct f cap with
  | case1 a b rest cut hc =>
    have h : (groupBoundary f a.start (a.count + b.count)).length > cap := hc
    simp [pairGroupsCounted, pairGroups, h]
  | case2 a b rest cut hc ih =>
    have h : ¬ (groupBoundary f a.start (a.count + b.count)).length > cap := hc
    simp only [pairGroupsCounted, pairGroups, h, if_false, ih, bind, Option.bind]
    cases pairGroups f cap rest <;> rfl
  | case3 rest hr =>
    rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · rfl
    · exact (hr a b rest rfl).elim

private theorem pairGroupsCounted_le (f : Formula) (cap : Nat) (xs : List Group) :
    (pairGroupsCounted f cap xs).2 ≤ xs.length ∧
      ∀ out, (pairGroupsCounted f cap xs).1 = some out →
        out.length + (pairGroupsCounted f cap xs).2 = xs.length := by
  induction xs using pairGroupsCounted.induct f cap with
  | case1 a b rest cut hc =>
    have h : (groupBoundary f a.start (a.count + b.count)).length > cap := hc
    simp [pairGroupsCounted, h]
  | case2 a b rest cut hc ih =>
    have h : ¬ (groupBoundary f a.start (a.count + b.count)).length > cap := hc
    simp only [pairGroupsCounted, h, if_false, List.length_cons]
    refine ⟨by have := ih.1; omega, ?_⟩
    intro out hout
    cases he : (pairGroupsCounted f cap rest).1 with
    | none => simp [he] at hout
    | some tail =>
      simp only [he, Option.map_some, Option.some.injEq] at hout
      rw [← hout, List.length_cons]
      have := ih.2 tail he
      omega
  | case3 rest hr =>
    rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [pairGroupsCounted]
    · simp [pairGroupsCounted]
    · exact (hr a b rest rfl).elim


private def balanceCounted (f : Formula) (cap : Nat) : Nat → List Group → Option QuotientTree × Nat
  | _, [group] => (some group.tree, 0)
  | 0, _ => (none, 0)
  | fuel + 1, groups =>
    let paired := pairGroupsCounted f cap groups
    match paired.1 with
    | none => (none, paired.2)
    | some next =>
      let tail := balanceCounted f cap fuel next
      (tail.1, paired.2 + tail.2)

private theorem balanceCounted_result (f : Formula) (cap fuel : Nat) (xs : List Group) :
    (balanceCounted f cap fuel xs).1 = balance f cap fuel xs := by
  induction fuel generalizing xs with
  | zero => rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl
  | succ fuel ih =>
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp only [balanceCounted, balance, pairGroupsCounted, pairGroups]
      exact ih []
    · rfl
    · simp only [balanceCounted, balance]
      rw [← pairGroupsCounted_result]
      cases (pairGroupsCounted f cap (a :: b :: rest)).1 <;> simp [ih]

private theorem balanceCounted_le (f : Formula) (cap fuel : Nat) (xs : List Group) :
    (balanceCounted f cap fuel xs).2 ≤ xs.length := by
  induction fuel generalizing xs with
  | zero => rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [balanceCounted]
  | succ fuel ih =>
    rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp only [balanceCounted, pairGroupsCounted, Nat.zero_add]
      exact ih []
    · simp [balanceCounted]
    · simp only [balanceCounted]
      have hpair := pairGroupsCounted_le f cap (a :: b :: rest)
      cases h : (pairGroupsCounted f cap (a :: b :: rest)).1 with
      | none => exact hpair.1
      | some next =>
        have hh := hpair.2 next h
        have ht := ih next
        dsimp only
        omega

/-- Count each attempted quotient boundary reconstruction, including the
cut that first exceeds the cap and causes a rejection. -/
def planQuotientCutCounted (f : Formula) (cap : Nat) : Option QuotientTree × Nat :=
  let leaves := quotientLeavesCounted f cap f.zipIdx
  match leaves.1 with
  | none => (none, leaves.2)
  | some groups =>
    let tree := balanceCounted f cap groups.length groups
    (tree.1.bind (fun t => if t.check cap then some t else none), leaves.2 + tree.2)

theorem planQuotientCutCounted_result (f : Formula) (cap : Nat) :
    (planQuotientCutCounted f cap).1 = planQuotient f cap := by
  simp only [planQuotientCutCounted, quotientLeavesCounted_result, planQuotient]
  split
  · rename_i hg
    simp only [hg, bind, Option.bind]
  · rename_i groups hg
    simp only [balanceCounted_result, hg, bind, Option.bind]

theorem planQuotientCutCounted_le (f : Formula) (cap : Nat) :
    (planQuotientCutCounted f cap).2 ≤ 2 * f.length := by
  have h := quotientLeavesCounted_le f cap f.zipIdx
  dsimp only [planQuotientCutCounted]
  split
  · have hl := h.1
    simp only [List.length_zipIdx] at hl
    omega
  · rename_i groups he
    have hl := h.1
    have hs := h.2 groups he
    have hb := balanceCounted_le f cap groups.length groups
    simp only [List.length_zipIdx] at hl hs
    dsimp only
    omega


end GuardedPooling.Affine
