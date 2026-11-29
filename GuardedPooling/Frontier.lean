import GuardedPooling.Family

/-! Exact table propagation for 3-CNF of bounded frontier width in its given clause order. -/
namespace GuardedPooling.Frontier

def rowVars (row : Clause) : List Nat := row.map Prod.fst

def vars (f : CNF) : List Nat := f.flatMap rowVars

def cut (seen : List Nat) (rest : CNF) : List Nat :=
  let remaining := vars rest
  (seen.filter remaining.contains).eraseDups

def bag (seen : List Nat) (row : Clause) (rest : CNF) : List Nat :=
  (rowVars row ++ cut seen (row :: rest)).eraseDups

/-- Every candidate bag includes the live cut and all variables of the current clause. -/
def fits (cap : Nat) (seen : List Nat) : CNF → Bool
  | [] => true
  | row :: rest =>
    decide ((bag seen row rest).length ≤ cap) && fits cap (bag seen row rest) rest

private theorem mem_cut {x : Nat} {seen : List Nat} {rest : CNF} :
    x ∈ cut seen rest ↔ x ∈ seen ∧ x ∈ vars rest := by
  simp [cut]

private theorem mem_bag {x : Nat} {seen : List Nat} {row : Clause} {rest : CNF} :
    x ∈ bag seen row rest ↔ x ∈ rowVars row ∨ x ∈ cut seen (row :: rest) := by
  simp [bag]


/-- After a clause, retaining the bag gives the same live variables as
retaining every variable ever seen. Dead variables can be discarded. -/
theorem mem_next_cut {x : Nat} {seen : List Nat} {row : Clause} {rest : CNF} :
    x ∈ cut (bag seen row rest) rest ↔ x ∈ rowVars row ++ seen ∧ x ∈ vars rest := by
  rw [mem_cut, List.mem_append]
  constructor
  · rintro ⟨hb, hr⟩
    exact ⟨(mem_bag.mp hb).imp id (fun h => (mem_cut.mp h).1), hr⟩
  · rintro ⟨hx, hr⟩
    refine ⟨mem_bag.mpr ?_, hr⟩
    exact hx.imp id (fun h => mem_cut.mpr ⟨h, List.mem_append_right _ hr⟩)

private theorem child_in_bag {x : Nat} {seen : List Nat} {row : Clause} {rest : CNF} :
    x ∈ cut (bag seen row rest) rest → x ∈ bag seen row rest :=
  fun h => (mem_cut.mp h).1

private theorem bag_rest_in_child {x : Nat} {seen : List Nat} {row : Clause} {rest : CNF}
    (hb : x ∈ bag seen row rest) (hr : x ∈ vars rest) :
    x ∈ cut (bag seen row rest) rest :=
  mem_cut.mpr ⟨hb, hr⟩


def project (s : Env) (keys : List Nat) : List Lit := keys.map fun x => (x, s x)

def asEnv (a : List Lit) : Env := fun x => a.contains (x, true)

private theorem asEnv_project (s : Env) (keys : List Nat) {x : Nat} (h : x ∈ keys) :
    asEnv (project s keys) x = s x := by
  cases hs : s x
  · have hn : (x, true) ∉ project s keys := by
      intro hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hm
      have hxy := congrArg Prod.fst hy
      have hval := congrArg Prod.snd hy
      change y = x at hxy
      subst y
      exact Bool.false_ne_true (hs.symm.trans hval)
    simpa [asEnv] using hn
  · have hm : (x, true) ∈ project s keys := List.mem_map.mpr ⟨x, h, by simp [hs]⟩
    simpa [asEnv] using hm

private theorem project_agree (s t : Env) (keys : List Nat) (h : project s keys = project t keys)
    {x : Nat} (hx : x ∈ keys) : s x = t x := by
  rw [← asEnv_project s keys hx, ← asEnv_project t keys hx, h]

def assignments : List Nat → List (List Lit)
  | [] => [[]]
  | x :: keys =>
    (assignments keys).map ((x, false) :: ·) ++ (assignments keys).map ((x, true) :: ·)

theorem assignments_length (keys : List Nat) : (assignments keys).length = 2 ^ keys.length := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    simp [assignments, ih, Nat.pow_succ, Nat.mul_two]

private theorem project_mem_assignments (s : Env) (keys : List Nat) :
    project s keys ∈ assignments keys := by
  induction keys with
  | nil => simp [project, assignments]
  | cons x xs ih =>
    cases h : s x <;> simp [project, assignments, h, show xs.map (fun y => (y, s y)) ∈ assignments xs from ih]

private def holdsBool (s : Env) (row : Clause) : Bool := row.any (fun l => s l.1 == l.2)

private theorem holdsBool_exact (s : Env) (row : Clause) :
    holdsBool s row = true ↔ Holds s row := by
  simp [holdsBool, Holds, List.any_eq_true]

private theorem holds_congr (s t : Env) (row : Clause)
    (h : ∀ x ∈ rowVars row, s x = t x) : Holds s row ↔ Holds t row := by
  constructor
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, hl, (h l.1 (List.mem_map.mpr ⟨l, hl, rfl⟩)).symm.trans hv⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, hl, (h l.1 (List.mem_map.mpr ⟨l, hl, rfl⟩)).trans hv⟩

def advance (seen : List Nat) (row : Clause) (rest : CNF) (child : List (List Lit)) :
    List (List Lit) :=
  let before := cut seen (row :: rest)
  let after := cut (bag seen row rest) rest
  (assignments (bag seen row rest)).filterMap fun a =>
    let s := asEnv a
    if holdsBool s row && child.contains (project s after) then some (project s before)
    else none

/-- A table contains exactly the cut assignments extendible to models of the suffix. -/
def TableExact (seen : List Nat) (f : CNF) (table : List (List Lit)) : Prop :=
  ∀ a, a ∈ table ↔ ∃ s, Models s f ∧ project s (cut seen f) = a

private theorem advance_exact (seen : List Nat) (row : Clause) (rest : CNF) (child : List (List Lit))
    (hchild : TableExact (bag seen row rest) rest child) :
    TableExact seen (row :: rest) (advance seen row rest child) := by
  intro a
  constructor
  · intro ha
    obtain ⟨candidate, hm, hlocal⟩ := List.mem_filterMap.mp ha
    let s := asEnv candidate
    have hchecked :
        (holdsBool s row && child.contains (project s (cut (bag seen row rest) rest))) = true ∧
          project s (cut seen (row :: rest)) = a := by
      change (if holdsBool s row && child.contains (project s (cut (bag seen row rest) rest))
        then some (project s (cut seen (row :: rest))) else none) = some a at hlocal
      split at hlocal
      · rename_i htest
        exact ⟨htest, Option.some.inj hlocal⟩
      · cases hlocal
    have ⟨hrow, hmem⟩ := Bool.and_eq_true_iff.mp hchecked.1
    obtain ⟨t, ht, hproj⟩ := (hchild _).mp (by simpa using hmem)
    let u : Env := fun x => if (bag seen row rest).contains x then s x else t x
    have hbag (x : Nat) (hx : x ∈ bag seen row rest) : u x = s x := by simp [u, hx]
    have htail : Models u rest := by
      apply (models_congr t u rest ?_).mp ht
      intro c hc l hl
      by_cases hb : l.1 ∈ bag seen row rest
      · have hv : l.1 ∈ vars rest := List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
        exact (project_agree t s _ hproj (bag_rest_in_child hb hv)).trans (hbag _ hb).symm
      · simp [u, hb]
    refine ⟨u, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with hc | hc
      · subst c
        exact (holds_congr s u row (fun x hx => (hbag x (mem_bag.mpr (Or.inl hx))).symm)).mp
          ((holdsBool_exact _ _).mp hrow)
      · exact htail c hc
    · rw [← hchecked.2]
      exact List.map_congr_left (fun x hx => by rw [hbag x (mem_bag.mpr (Or.inr hx))])
  · rintro ⟨s, hs, rfl⟩
    let candidate := project s (bag seen row rest)
    let t := asEnv candidate
    have hagree (x : Nat) (hx : x ∈ bag seen row rest) : t x = s x := asEnv_project s _ hx
    have hrow : holdsBool t row = true := (holdsBool_exact _ _).mpr
      ((holds_congr t s row (fun x hx => hagree x (mem_bag.mpr (Or.inl hx)))).mpr (hs row (by simp)))
    have hproj : project t (cut (bag seen row rest) rest) =
        project s (cut (bag seen row rest) rest) :=
      List.map_congr_left (fun x hx => by rw [hagree x (child_in_bag hx)])
    have hc : project t (cut (bag seen row rest) rest) ∈ child :=
      (hchild _).mpr ⟨s, fun c hc => hs c (List.mem_cons_of_mem _ hc), hproj.symm⟩
    have hcur : project t (cut seen (row :: rest)) = project s (cut seen (row :: rest)) :=
      List.map_congr_left (fun x hx => by rw [hagree x (mem_bag.mpr (Or.inr hx))])
    apply List.mem_filterMap.mpr
    refine ⟨candidate, project_mem_assignments _ _, ?_⟩
    have ht : (holdsBool t row && child.contains (project t (cut (bag seen row rest) rest))) = true :=
      Bool.and_eq_true_iff.mpr ⟨hrow, by simpa using hc⟩
    change (if holdsBool t row && child.contains (project t (cut (bag seen row rest) rest))
      then some (project t (cut seen (row :: rest))) else none) =
        some (project s (cut seen (row :: rest)))
    rw [if_pos ht, hcur]

/-- The width check runs before the current bag's assignments are constructed. -/
def table (cap : Nat) (seen : List Nat) : CNF → Option (List (List Lit))
  | [] => some [[]]
  | row :: rest => do
    if (bag seen row rest).length > cap then none else
    let child ← table cap (bag seen row rest) rest
    pure (advance seen row rest child)

theorem table_exact (cap : Nat) (seen : List Nat) (f : CNF) (rows : List (List Lit))
    (h : table cap seen f = some rows) : TableExact seen f rows := by
  induction f generalizing seen rows with
  | nil =>
    have he : rows = [[]] := (Option.some.inj h).symm
    subst rows
    intro a
    have hc : cut seen [] = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [mem_cut, vars])
    simp [hc, project, Models, eq_comm]
  | cons row rest ih =>
    by_cases hw : (bag seen row rest).length > cap
    · simp [table, hw] at h
    · cases hc : table cap (bag seen row rest) rest with
      | none => simp [table, hw, hc] at h
      | some ts =>
        have hr : advance seen row rest ts = rows := by simpa [table, hw, hc] using h
        rw [← hr]
        exact advance_exact seen row rest ts (ih _ _ hc)

theorem table_complete (cap : Nat) (seen : List Nat) (f : CNF) (h : fits cap seen f = true) :
    ∃ rows, table cap seen f = some rows := by
  induction f generalizing seen with
  | nil => exact ⟨[[]], rfl⟩
  | cons row rest ih =>
    obtain ⟨hw, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ts, ht⟩ := ih _ hr
    exact ⟨advance seen row rest ts, by simp [table, Nat.not_lt_of_ge (of_decide_eq_true hw), ht]⟩

private def strictClause (row : Clause) : Bool :=
  decide (row.length = 3 ∧ (rowVars row).Nodup)

def classify (cap : Nat) (f : CNF) : Option (Decision f) := do
  if !f.all strictClause then none else
  match h : table cap [] f with
  | none => none
  | some rows =>
    some ⟨rows.contains [], by
      rw [List.contains_iff_mem, table_exact cap [] f rows h]
      simp [cut, project, Sat]⟩

theorem classify_complete (cap : Nat) (f : CNF) (hs : Strict3CNF f) (hf : fits cap [] f = true) :
    ∃ d, classify cap f = some d := by
  have hstrict : f.all strictClause = true :=
    List.all_eq_true.mpr (fun row hr => decide_eq_true (hs row hr))
  obtain ⟨rows, hrows⟩ := table_complete cap [] f hf
  simp only [classify, hstrict, Bool.not_true, Bool.false_eq_true, if_false]
  split
  · rename_i he
    rw [hrows] at he
    cases he
  · exact ⟨_, rfl⟩


theorem table_fits (cap : Nat) (seen : List Nat) (f : CNF) (rows : List (List Lit))
    (h : table cap seen f = some rows) : fits cap seen f = true := by
  induction f generalizing seen rows with
  | nil => rfl
  | cons row rest ih =>
    by_cases hw : (bag seen row rest).length > cap
    · simp [table, hw] at h
    · cases hc : table cap (bag seen row rest) rest with
      | none => simp [table, hw, hc] at h
      | some ts =>
        have ha : (bag seen row rest).length ≤ cap := Nat.le_of_not_gt hw
        simp [fits, ha, ih _ _ hc]

theorem classify_accepts (cap : Nat) (f : CNF) :
    (∃ d, classify cap f = some d) ↔ Strict3CNF f ∧ fits cap [] f = true := by
  refine ⟨?_, fun h => classify_complete cap f h.1 h.2⟩
  rintro ⟨d, hd⟩
  unfold classify at hd
  split at hd
  · cases hd
  · rename_i hs
    have hstrict : f.all strictClause = true := by
      cases h : f.all strictClause <;> simp_all
    refine ⟨fun row hr => of_decide_eq_true (List.all_eq_true.mp hstrict row hr), ?_⟩
    split at hd
    · cases hd
    · rename_i htable
      exact table_fits _ _ _ _ htable

theorem table_size (cap : Nat) (seen : List Nat) (f : CNF) (rows : List (List Lit))
    (h : table cap seen f = some rows) : rows.length ≤ 2 ^ cap := by
  cases f with
  | nil =>
    have he : rows = [[]] := (Option.some.inj h).symm
    simpa [he] using Nat.succ_le_of_lt (Nat.two_pow_pos cap)
  | cons row rest =>
    by_cases hw : (bag seen row rest).length > cap
    · simp [table, hw] at h
    · cases hc : table cap (bag seen row rest) rest with
      | none => simp [table, hw, hc] at h
      | some ts =>
        have hr : advance seen row rest ts = rows := by simpa [table, hw, hc] using h
        rw [← hr, advance]
        exact Nat.le_trans (List.length_filterMap_le _ _) (by
          rw [assignments_length]
          exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hw))

/-- Reserve one clause test and up to one entire child-table scan per
candidate. The charge bounds table propagation work, with list and
variable preprocessing accounted for separately. -/
def tableCounted (cap : Nat) (seen : List Nat) : CNF → Option (List (List Lit)) × Nat
  | [] => (some [[]], 0)
  | row :: rest =>
    let width := (bag seen row rest).length
    if width > cap then (none, 0)
    else
      let child := tableCounted cap (bag seen row rest) rest
      match child.1 with
      | none => (none, child.2)
      | some rows => (some (advance seen row rest rows), child.2 + 2^width * (rows.length + 1))

theorem tableCounted_result (cap : Nat) (seen : List Nat) (f : CNF) :
    (tableCounted cap seen f).1 = table cap seen f := by
  induction f generalizing seen with
  | nil => rfl
  | cons row rest ih =>
    by_cases hw : (bag seen row rest).length > cap
    · simp [tableCounted, table, hw]
    · cases hc : table cap (bag seen row rest) rest <;> simp [tableCounted, table, hw, ih, hc]

theorem tableCounted_bound (cap : Nat) (seen : List Nat) (f : CNF) :
    (tableCounted cap seen f).2 ≤ f.length * (2^cap * (2^cap + 1)) := by
  induction f generalizing seen with
  | nil => simp [tableCounted]
  | cons row rest ih =>
    by_cases hw : (bag seen row rest).length > cap
    · simp [tableCounted, hw]
    · have hr := ih (bag seen row rest)
      cases hc : table cap (bag seen row rest) rest with
      | none =>
        simpa [tableCounted, hw, tableCounted_result, hc] using
          Nat.le_trans hr (Nat.mul_le_mul_right _ (Nat.le_succ _))
      | some rows =>
        have hz := table_size cap _ _ _ hc
        have hstep : 2^(bag seen row rest).length * (rows.length + 1) ≤ 2^cap * (2^cap + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hw))
            (Nat.add_le_add_right hz _)
        simpa [tableCounted, hw, tableCounted_result, hc, Nat.add_mul] using Nat.add_le_add hr hstep

/-- With a logarithmic width cap, the reserved table work is polynomial in size. -/
theorem tableCounted_log_bound (seen : List Nat) (f : CNF) (size : Nat) :
    (tableCounted (size + 1).log2 seen f).2 ≤ f.length * ((size + 1) * (size + 2)) := by
  have hp : (2 : Nat)^(size + 1).log2 ≤ size + 1 := Nat.log2_self_le (by omega)
  exact Nat.le_trans (tableCounted_bound _ _ _) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul hp (Nat.add_le_add_right hp 1)))


end GuardedPooling.Frontier

