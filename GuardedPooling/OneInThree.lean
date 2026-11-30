import GuardedPooling.Unrestricted

namespace GuardedPooling.OneInThree

abbrev Triple := Lit × Lit × Lit

private def neg (l : Lit) : Lit := (l.1, !l.2)
private def truth (s : Env) (l : Lit) : Bool := s l.1 == l.2

def ExactOne (s : Env) (row : Triple) : Prop :=
  (truth s row.1).toNat + (truth s row.2.1).toNat + (truth s row.2.2).toNat = 1

def Satisfiable (rows : List Triple) : Prop :=
  ∃ s, ∀ row ∈ rows, ExactOne s row

/-- The original clause enforces at least one true literal. The three
binary clauses forbid each pair from being simultaneously true. -/
def encodeRow : Triple → CNF
  | (a,b,c) => [[a,b,c], [neg a, neg b], [neg a, neg c], [neg b, neg c]]

def encode (rows : List Triple) : CNF := rows.flatMap encodeRow

private theorem truth_neg (s : Env) (l : Lit) : truth s (neg l) = !truth s l := by
  rcases l with ⟨x,b⟩
  cases b <;> cases h : s x <;> simp [truth, neg, h]

private theorem holds_truth (s : Env) (l : Lit) (row : Clause) :
    Holds s (l :: row) ↔ truth s l = true ∨ Holds s row := by
  simp [holds_cons, truth]

theorem encodeRow_exact (s : Env) (row : Triple) : Models s (encodeRow row) ↔ ExactOne s row := by
  obtain ⟨a,b,c⟩ := row
  cases ha : truth s a <;> cases hb : truth s b <;> cases hc : truth s c <;>
    simp [Models, encodeRow, ExactOne, holds_truth, truth_neg, ha, hb, hc,
      show ¬ Holds s [] from by simp [Holds]]

theorem encode_exact (rows : List Triple) : Sat (encode rows) ↔ Satisfiable rows := by
  have hm (s : Env) : Models s (encode rows) ↔ ∀ row ∈ rows, ExactOne s row := by
    induction rows with
    | nil => simp [encode, Models]
    | cons row rest ih =>
      change Models s (encodeRow row ++ encode rest) ↔ _
      constructor
      · intro h q hq
        obtain ⟨head, tail⟩ := (models_append s _ _).mp h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (encodeRow_exact _ _).mp head
        · exact (ih.mp tail) q hq
      · intro h
        exact (models_append s _ _).mpr ⟨(encodeRow_exact _ _).mpr (h _ (by simp)),
          ih.mpr (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩
  exact exists_congr hm

theorem encode_length (rows : List Triple) : (encode rows).length = 4 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨a,b,c⟩ := row
    change (encodeRow (a,b,c) ++ encode rest).length = _
    simp [encodeRow, ih, Nat.mul_add, Nat.add_comm] <;> omega

private def oddParityRows : Triple → CNF
  | (a,b,c) => [[a,b,c], [a,neg b,neg c], [neg a,b,neg c], [neg a,neg b,c]]

private theorem oddParityRows_sound (s : Env) (row : Triple) (h : ExactOne s row) :
    Models s (oddParityRows row) := by
  obtain ⟨a,b,c⟩ := row
  cases ha : truth s a <;> cases hb : truth s b <;> cases hc : truth s c <;>
    simp_all [Models, oddParityRows, ExactOne, holds_truth, truth_neg,
      show ¬ Holds s [] from by simp [Holds]]

private def affineInput (rows : List Triple) : CNF :=
  encode rows ++ rows.flatMap oddParityRows

theorem affineInput_length (rows : List Triple) : (affineInput rows).length = 8 * rows.length := by
  have parityLength : (rows.flatMap oddParityRows).length = 4 * rows.length := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨a,b,c⟩ := row
      change (oddParityRows (a,b,c) ++ rest.flatMap oddParityRows).length = _
      simp [oddParityRows, ih, Nat.mul_add, Nat.add_comm] <;> omega
  simp only [affineInput, List.length_append, parityLength, encode_length]
  omega

private theorem affineInput_sound (rows : List Triple) (h : Satisfiable rows) :
    Sat (affineInput rows) := by
  obtain ⟨s, hs⟩ := h
  have hm : Models s (encode rows) := by
    intro r hr
    obtain ⟨row, hrow, hp⟩ := List.mem_flatMap.mp hr
    exact (encodeRow_exact s row).mpr (hs row hrow) r hp
  refine ⟨s, (models_append s _ _).mpr ⟨hm, ?_⟩⟩
  intro r hr
  obtain ⟨row, hrow, hp⟩ := List.mem_flatMap.mp hr
  exact oddParityRows_sound s row (hs row hrow) r hp

private def refutedBy : Except String Affine.Preprocessed → Bool
  | .ok .contradictory => true
  | .ok (.residual _ f) => f.contains []
  | .error _ => false

/-- Expose the odd-parity consequences to affine elimination, retaining the
pairwise exclusions so a forced all-true triple gives a contradiction. -/
def affineRefutes (rows : List Triple) : Bool :=
  refutedBy (Affine.preprocess (affineInput rows))

theorem affineRefutes_sound (rows : List Triple) (h : affineRefutes rows = true) :
    ¬ Satisfiable rows := by
  intro hs
  have hm := affineInput_sound rows hs
  unfold affineRefutes refutedBy at h
  split at h
  · rename_i he
    exact (Affine.preprocess_exact _ _ he).mpr hm
  · rename_i n f he
    obtain ⟨s, model⟩ := (Affine.preprocess_exact _ _ he).mpr hm
    have empty := model [] (List.contains_iff_mem.mp h)
    simp [Affine.HoldsRow] at empty
  · contradiction

/-- The residual affine representation after parameterization and normalization. -/
theorem affineResidual_size (rows : List Triple) (n : Nat) (residual : Affine.Formula)
    (h : Affine.preprocess (affineInput rows) = .ok (.residual n residual)) :
    n ≤ 3 * (8 * rows.length) ∧
      residual.length ≤ 2 * (8 * rows.length) * (8 * rows.length) ∧
      ∀ row ∈ residual, row.length ≤ 3 := by
  obtain ⟨hw, hl⟩ := Affine.preprocess_sizes _ _ _ h
  exact ⟨by simpa only [affineInput_length] using Affine.preprocess_dimension_le _ _ _ h,
    by simpa only [affineInput_length] using hl, hw⟩

/-- Covered preprocessing units for the exact affine refutation check.
Canonical sorting, mask packing and residual construction have separate costs. -/
def affineRefutesCounted (rows : List Triple) : Bool × Nat :=
  let input := affineInput rows
  let work := Affine.preprocessEliminationCounted input
  (refutedBy work.1, Affine.preprocessingParityVisits input + work.2)

theorem affineRefutesCounted_result (rows : List Triple) :
    (affineRefutesCounted rows).1 = affineRefutes rows := by
  simp [affineRefutesCounted, affineRefutes, Affine.preprocessEliminationCounted_result]

theorem affineRefutesCounted_le (rows : List Triple) :
    (affineRefutesCounted rows).2 ≤ 18 * (8 * rows.length)^2 +
      Affine.preprocessingEliminationLimit (8 * rows.length) := by
  simpa only [affineRefutesCounted, affineInput_length] using
    Nat.add_le_add (Affine.preprocessingParityVisits_le (affineInput rows))
      (Affine.preprocessEliminationCounted_cost (affineInput rows))

/-- Try the two constant coordinate assignments and each single-coordinate
assignment. Every SAT exit checks the resulting affine model. -/
private def witness (n : Nat) (f : Affine.Formula) : Bool :=
  let check := fun s => f.all (fun row => row.any (Affine.formValue n s))
  check (fun _ => false) || check (fun _ => true) ||
    (List.range n).any (fun i => check (fun j => j == i))

private theorem witness_sound (n : Nat) (f : Affine.Formula) (h : witness n f = true) :
    ∃ s, Affine.ModelsAffine n s f := by
  have check (s : Env) (hs : f.all (fun row => row.any (Affine.formValue n s)) = true) :
      ∃ s, Affine.ModelsAffine n s f := by
    exact ⟨s, fun row hr => List.any_eq_true.mp (List.all_eq_true.mp hs row hr)⟩
  simp only [witness, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact check _ h
  · exact check _ h
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    exact check _ hi

private def affineExit (p : Except String Affine.Preprocessed) : Option Bool :=
  if refutedBy p then some false else
  match p with
  | .ok (.residual n f) => if witness n f then some true else none
  | _ => none

def affineVerdict (rows : List Triple) : Option Bool :=
  affineExit (Affine.preprocess (affineInput rows))

theorem affineVerdict_exact (rows : List Triple) (b : Bool)
    (h : affineVerdict rows = some b) : b = true ↔ Satisfiable rows := by
  unfold affineVerdict affineExit at h
  split at h
  · rename_i he
    have hb : false = b := Option.some.inj h
    subst b
    simp [affineRefutes_sound rows he]
  · split at h
    · rename_i n f he
      split at h
      · rename_i hw
        have hb : true = b := Option.some.inj h
        subst b
        have hs : Sat (affineInput rows) :=
          (Affine.preprocess_exact _ _ he).mp (witness_sound n f hw)
        obtain ⟨s, hs⟩ := hs
        simp only [true_iff]
        exact (encode_exact rows).mp ⟨s, ((models_append s _ _).mp hs).1⟩
      · contradiction
    · contradiction

def decide (size : Nat) (rows : List Triple) : Bool :=
  match affineVerdict rows with
  | some b => b
  | none => (Unrestricted.decide size (encode rows)).result

theorem decide_exact (size : Nat) (rows : List Triple) :
    decide size rows = true ↔ Satisfiable rows := by
  cases h : affineVerdict rows
  · simpa [decide, h] using
      (Unrestricted.decide size (encode rows)).correct.trans (encode_exact rows)
  · simpa [decide, h] using affineVerdict_exact rows _ h

def decideCounted (size : Nat) (rows : List Triple) : Bool × Nat :=
  match affineVerdict rows with
  | some b => (b, 0)
  | none => Unrestricted.decideBranchCounted size (encode rows)

theorem decideCounted_result (size : Nat) (rows : List Triple) :
    (decideCounted size rows).1 = decide size rows := by
  cases h : affineVerdict rows <;>
    simp [decideCounted, decide, h, Unrestricted.decideBranchCounted_result]

theorem affineRefutation_zeroFallback (size : Nat) (rows : List Triple)
    (h : (affineRefutesCounted rows).1 = true) :
    decideCounted size rows = (false, 0) := by
  rw [affineRefutesCounted_result] at h
  simp [decideCounted, affineVerdict, affineExit, affineRefutes] at h ⊢
  rw [if_pos h]

/-- Standard DIMACS syntax, interpreted as exactly one true literal per row. -/
def triples : CNF → Except String (List Triple)
  | [] => .ok []
  | [a,b,c] :: rest => (triples rest).map ((a,b,c) :: ·)
  | _ => .error "Expected exactly three literals in each 1-in-3-SAT row"

def solveDimacs (input : String) : Except String (Bool × Nat) := do
  let f ← Dimacs.parseDimacs input
  let rows ← triples f
  return decideCounted input.utf8ByteSize rows

theorem solveDimacs_exact (input : String) (f : CNF) (rows : List Triple)
    (parsed : Dimacs.parseDimacs input = .ok f) (shaped : triples f = .ok rows) :
    ∃ out, solveDimacs input = .ok out ∧ (out.1 = true ↔ Satisfiable rows) := by
  exact ⟨_, by simp [solveDimacs, parsed, shaped, Bind.bind, Except.bind, Pure.pure, Except.pure],
    (decideCounted_result _ _ ▸ decide_exact input.utf8ByteSize rows)⟩

end GuardedPooling.OneInThree
