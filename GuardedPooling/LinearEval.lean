import GuardedPooling.Affine

namespace GuardedPooling.Affine

theorem coordinate_eq (i : Nat) : coordinate i = 2 ^ i := by
  simp [coordinate, Nat.shiftLeft_eq]

theorem coordinate_lt (i n : Nat) (hi : i < n) : coordinate i < 2 ^ n := by
  rw [coordinate_eq]
  exact Nat.pow_lt_pow_right (by decide) hi

theorem dot_coordinate (n : Nat) (s : Env) (i : Nat) :
    dot n s (coordinate i) = (decide (i < n) && s i) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih, coordinate_eq, Nat.testBit_two_pow]
    by_cases h : i = n
    · subst i
      simp
    · have hl : i < n + 1 ↔ i < n := by omega
      simp [hl, h]

theorem word_split (w n : Nat) (h : w < 2 ^ (n + 1)) :
    w = (w % 2 ^ n) ^^^ (if w.testBit n then coordinate n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · have hne : n ≠ i := by omega
    cases w.testBit n <;> simp [coordinate_eq, hne, hi]
  · by_cases he : i = n
    · subst i
      cases w.testBit n <;> simp [coordinate_eq]
    · have hh : n + 1 ≤ i := by omega
      have hz : w.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hh))
      have hne : n ≠ i := Ne.symm he
      cases w.testBit n <;> simp [coordinate_eq, hne, hi, hz]

/-- Values on coordinate vectors determine every linear evaluation below the dimension. -/
theorem linear_eval (F : Word → Bool) (h0 : F 0 = false)
    (hxor : ∀ a b, F (a ^^^ b) = xor (F a) (F b))
    (n : Nat) (w : Word) (hw : w < 2 ^ n) :
    F w = dot n (fun i => F (coordinate i)) w := by
  induction n generalizing w with
  | zero =>
    have hz : w = 0 := by simp at hw; omega
    simp [hz, h0, dot]
  | succ n ih =>
    let lower := w % 2 ^ n
    let top := if w.testBit n then coordinate n else 0
    have hl : lower < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
    have he : w = lower ^^^ top := word_split w n hw
    have ht : dot n (fun i => F (coordinate i)) top = false := by
      cases h : w.testBit n <;> simp [top, h, dot_coordinate, dot_zero]
    have hb : F top = (w.testBit n && F (coordinate n)) := by
      cases h : w.testBit n <;> simp [top, h, h0]
    have hd : dot n (fun i => F (coordinate i)) w =
        dot n (fun i => F (coordinate i)) lower := by
      conv => lhs; rw [he]
      rw [dot_xor, ht]
      simp
    calc
      F w = xor (F lower) (F top) := by rw [← hxor, ← he]
      _ = _ := by rw [ih lower hl, hb]; simp only [dot, hd]

theorem reduce_on_span (basis : Basis) (he : Echelon basis) (w : Word)
    (hw : InSpan (vectors basis) w) : (reduce basis ⟨w, 0⟩).vector = 0 := by
  induction hw with
  | zero => simp
  | generator hm =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have heq : (⟨p.2.vector, 0⟩ : Row) = rowXor p.2 ⟨0, p.2.tag⟩ := by
      ext <;> simp [rowXor]
    rw [heq, reduce_linear, reduce_basis_row basis he hp, reduce_zero_vector, zero_rowXor]
  | @add x y _ _ ha hb =>
    have heq : (⟨x ^^^ y, 0⟩ : Row) = rowXor ⟨x, 0⟩ ⟨y, 0⟩ := by simp [rowXor]
    rw [heq, reduce_linear]
    simp [rowXor, ha, hb]

theorem coordinates_complete (basis : Basis) (he : Echelon basis) (w : Word)
    (hw : InSpan (vectors basis) w) : ∃ c, coordinates basis w = .ok c := by
  have hz := reduce_on_span basis he w hw
  exact ⟨(reduce basis ⟨w, 0⟩).tag, by simp [coordinates, hz]⟩

private def projectWord (basis : Basis) (w : Word) : Word :=
  w ^^^ (reduce basis ⟨w, 0⟩).vector

private theorem projectWord_linear (basis : Basis) (a b : Word) :
    projectWord basis (a ^^^ b) = projectWord basis a ^^^ projectWord basis b := by
  have he : (⟨a ^^^ b, 0⟩ : Row) = rowXor ⟨a, 0⟩ ⟨b, 0⟩ := by simp [rowXor]
  unfold projectWord
  rw [he, reduce_linear]
  simp only [rowXor]
  ac_rfl

theorem extend_linear (n : Nat) (ws : List Word)
    (F : (w : Word) → InSpan ws w → Bool) (h0 : F 0 .zero = false)
    (hadd : ∀ x y (hx : InSpan ws x) (hy : InSpan ws y),
      F (x ^^^ y) (.add hx hy) = xor (F x hx) (F y hy)) :
    ∃ s : Env, ∀ w (hwa : InSpan ws w), w < 2 ^ n → dot n s w = F w hwa := by
  let basis := spanBasis ws
  have hp (w : Word) : InSpan ws (projectWord basis w) :=
    (spanBasis_exact ws _).mp (reduce_difference_span basis ⟨w, 0⟩)
  let G (w : Word) := F (projectWord basis w) (hp w)
  have congr (x y : Word) (hx : InSpan ws x) (hy : InSpan ws y) (h : x = y) :
      F x hx = F y hy := by subst y; rfl
  have hex (x y : Word) : G (x ^^^ y) = xor (G x) (G y) := by
    unfold G
    exact (congr _ _ _ _ (projectWord_linear basis x y)).trans (hadd _ _ _ _)
  have hzero : G 0 = false := by
    unfold G
    have hx : projectWord basis 0 = 0 := by simp [projectWord]
    exact (congr _ _ _ _ hx).trans h0
  refine ⟨fun i => G (coordinate i), ?_⟩
  intro w hwa hw
  have hfix : projectWord basis w = w := by
    simp [projectWord, reduce_on_span basis (spanBasis_echelon ws) w ((spanBasis_exact ws w).mpr hwa)]
  rw [← linear_eval G hzero hex n w hw]
  unfold G
  exact congr _ _ _ _ hfix

theorem span_append_split (left right : List Word) {w : Word}
    (hw : InSpan (left ++ right) w) :
    ∃ a b, InSpan left a ∧ InSpan right b ∧ a ^^^ b = w := by
  induction hw with
  | zero => exact ⟨0, 0, .zero, .zero, by simp⟩
  | generator hw =>
    rcases List.mem_append.mp hw with h | h
    · exact ⟨_, 0, .generator h, .zero, by simp⟩
    · exact ⟨0, _, .zero, .generator h, by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a, b, hla, hra, rfl⟩ := ha
    obtain ⟨c, d, hlc, hrc, rfl⟩ := hb
    exact ⟨a ^^^ c, b ^^^ d, .add hla hlc, .add hra hrc, by ac_rfl⟩

theorem dot_congr_span (n : Nat) (s t : Env) (words : List Word)
    (h : ∀ w ∈ words, dot n s w = dot n t w) {w : Word} (hw : InSpan words w) :
    dot n s w = dot n t w := by
  induction hw with
  | zero => simp [dot_zero]
  | generator hmem => exact h _ hmem
  | add _ _ hx hy => simp [dot_xor, hx, hy]

theorem glue (n : Nat) (a b : Env) (left right : List Word)
    (agree : ∀ w ∈ intersection left right, dot n a w = dot n b w) :
    ∃ s : Env,
      (∀ w, InSpan left w → w < 2 ^ n → dot n s w = dot n a w) ∧
      (∀ w, InSpan right w → w < 2 ^ n → dot n s w = dot n b w) := by
  classical
  let value (w : Word) (v : Bool) := ∃ x y, InSpan left x ∧ InSpan right y ∧
    x ^^^ y = w ∧ v = xor (dot n a x) (dot n b y)
  have existsVal (w : Word) (hw : InSpan (left ++ right) w) : ∃ v, value w v := by
    obtain ⟨x, y, hx, hy, he⟩ := span_append_split left right hw
    exact ⟨_, x, y, hx, hy, he, rfl⟩
  have uniqueVal (w : Word) (v v' : Bool) (hv : value w v) (hv' : value w v') : v = v' := by
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hv
    obtain ⟨x', y', hx', hy', hxy', rfl⟩ := hv'
    have hsum : x ^^^ x' = y ^^^ y' := by
      have h : (x ^^^ y) ^^^ (x' ^^^ y') = 0 := by rw [hxy, hxy']; simp
      have he : (x ^^^ y) ^^^ (x' ^^^ y') = (x ^^^ x') ^^^ (y ^^^ y') := by ac_rfl
      rw [he] at h
      have hh := congrArg (· ^^^ (y ^^^ y')) h
      simpa [Nat.xor_assoc] using hh
    have hl : InSpan left (x ^^^ x') := .add hx hx'
    have hr : InSpan right (x ^^^ x') := hsum ▸ InSpan.add hy hy'
    have h : xor (dot n a x) (dot n a x') = xor (dot n b y) (dot n b y') := by
      rw [← dot_xor, ← dot_xor, ← hsum]
      exact dot_congr_span n a b _ agree (intersection_complete left right _ hl hr)
    cases hax : dot n a x <;> cases hax' : dot n a x' <;> cases hby : dot n b y <;>
      cases hby' : dot n b y' <;> simp [hax, hax', hby, hby'] at h ⊢
  let F (w : Word) (hw : InSpan (left ++ right) w) := Classical.choose (existsVal w hw)
  have F_spec (w : Word) (hw : InSpan (left ++ right) w) : value w (F w hw) :=
    Classical.choose_spec (existsVal w hw)
  have F_zero : F 0 .zero = false :=
    uniqueVal 0 _ _ (F_spec 0 .zero) ⟨0, 0, .zero, .zero, by simp, by simp [dot_zero]⟩
  have F_add (x y : Word) (hx : InSpan (left ++ right) x) (hy : InSpan (left ++ right) y) :
      F (x ^^^ y) (.add hx hy) = xor (F x hx) (F y hy) := by
    apply uniqueVal _ _ _ (F_spec _ (.add hx hy))
    obtain ⟨xl, xr, hxl, hxr, rfl, ex⟩ := F_spec x hx
    obtain ⟨yl, yr, hyl, hyr, rfl, ey⟩ := F_spec y hy
    refine ⟨xl ^^^ yl, xr ^^^ yr, .add hxl hyl, .add hxr hyr, by ac_rfl, ?_⟩
    rw [ex, ey, dot_xor, dot_xor]
    cases dot n a xl <;> cases dot n a yl <;> cases dot n b xr <;> cases dot n b yr <;> rfl
  obtain ⟨s, hs⟩ := extend_linear n (left ++ right) F F_zero F_add
  refine ⟨s, ?_, ?_⟩
  · intro w hw hl
    have hws : InSpan (left ++ right) w := hw.mono (fun _ hm => List.mem_append_left _ hm)
    rw [hs w hws hl]
    exact uniqueVal w _ _ (F_spec w hws) ⟨w, 0, hw, .zero, by simp, by simp [dot_zero]⟩
  · intro w hw hl
    have hws : InSpan (left ++ right) w := hw.mono (fun _ hm => List.mem_append_right _ hm)
    rw [hs w hws hl]
    exact uniqueVal w _ _ (F_spec w hws) ⟨0, w, .zero, hw, by simp, by simp [dot_zero]⟩

theorem span_intersection_split (a b exterior : List Word) (w : Word)
    (hw : InSpan (intersection (a ++ b) exterior) w) :
    InSpan (intersection a (b ++ exterior) ++ intersection b (a ++ exterior)) w := by
  obtain ⟨hab, hout⟩ := intersection_sound _ _ _ hw
  obtain ⟨u, v, hu, hv, rfl⟩ := span_append_split a b hab
  have uout : InSpan (b ++ exterior) u := by
    have h := InSpan.add (hv.mono (fun _ hm => List.mem_append_left exterior hm))
      (hout.mono (fun _ hm => List.mem_append_right b hm))
    conv at h => arg 2; rw [Nat.xor_comm u v]
    rw [← Nat.xor_assoc, Nat.xor_self] at h
    simpa using h
  have vout : InSpan (a ++ exterior) v := by
    have h := InSpan.add (hu.mono (fun _ hm => List.mem_append_left exterior hm))
      (hout.mono (fun _ hm => List.mem_append_right a hm))
    rw [← Nat.xor_assoc, Nat.xor_self] at h
    simpa using h
  exact .add
    ((intersection_complete a _ _ hu uout).mono (fun _ hm => List.mem_append_left _ hm))
    ((intersection_complete b _ _ hv vout).mono (fun _ hm => List.mem_append_right _ hm))

theorem sibling_intersections (a b exterior : List Word) (w : Word) :
    InSpan (intersection (intersection a (b ++ exterior)) (intersection b (a ++ exterior))) w ↔
      InSpan (intersection a b) w := by
  simp only [intersection_exact]
  constructor
  · exact fun h => ⟨h.1.1, h.2.1⟩
  · exact fun ⟨ha, hb⟩ => ⟨⟨ha, hb.mono (fun _ hm => List.mem_append_left _ hm)⟩,
      ⟨hb, ha.mono (fun _ hm => List.mem_append_left _ hm)⟩⟩

theorem glue_boundary (n : Nat) (s t : Env) (a b outside : List Word)
    (agree : ∀ w ∈ intersection (intersection a (b ++ outside))
      (intersection b (a ++ outside)), dot n s w = dot n t w) :
    ∃ joined : Env,
      (∀ w, InSpan a w → w < 2 ^ n → dot n joined w = dot n s w) ∧
      (∀ w, InSpan b w → w < 2 ^ n → dot n joined w = dot n t w) := by
  apply glue n s t a b
  intro w hw
  exact dot_congr_span n s t _ agree
    ((sibling_intersections a b outside w).mpr (.generator hw))

end GuardedPooling.Affine
