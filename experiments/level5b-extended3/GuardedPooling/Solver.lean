import GuardedPooling.Quotient
import GuardedPooling.Accounting

namespace GuardedPooling.Affine

private def rowSupport (basis : Basis) (row : List Form) : Except String Word := do
  let tags ← row.mapM (fun l => coordinates basis l.1)
  pure (tags.foldl (· ||| ·) 0)

def components (f : Formula) : Except String (List Formula × Bool) := do
  let ws := forms f
  let basis := indexedBasis ws
  let supports ← f.mapM (rowSupport basis)
  let groups := supports.foldl (fun groups w =>
    let linked := groups.filter (fun g => g &&& w != 0)
    let separate := groups.filter (fun g => g &&& w == 0)
    ((linked.foldl (· ||| ·) w) :: separate)) []
  let groups := groups.reverse.map (fun g => (f.zip supports).filterMap fun (clause, tag) =>
    if g &&& tag == 0 then none else some clause)
  pure (groups, basis.length == ws.length)

def substituteGuard (g : Word) (b : Bool) (l : Form) : Form :=
  if l.1.testBit g.log2 then (l.1 ^^^ g, xor l.2 b) else l

theorem substituteGuard_exact (n : Nat) (s : Env) (g : Word) (b : Bool) (l : Form)
    (hg : dot n s g = b) : formValue n s (substituteGuard g b l) = formValue n s l := by
  rcases l with ⟨w, offset⟩
  unfold substituteGuard
  split
  · simp only [formValue, dot_xor, hg]
    cases dot n s w <;> cases b <;> cases offset <;> rfl
  · rfl

def restrictGuard (f : Formula) (g : Word) (b : Bool) : Formula :=
  normalize (f.filterMap fun row =>
    if row.contains (g, !b) then none
    else some ((row.filter (fun p => p.1 != g)).map (substituteGuard g b)))

theorem restrictGuard_exact (f : Formula) (n : Nat) (s : Env) (g : Word) (b : Bool)
    (hg : dot n s g = b) :
    ModelsAffine n s (restrictGuard f g b) ↔ ModelsAffine n s f := by
  have hguard (offset : Bool) : formValue n s (g, offset) = true ↔ offset = !b := by
    simp only [formValue, hg]
    cases offset <;> cases b <;> decide
  have hrow (row : List Form) (hmiss : (g, !b) ∉ row) :
      HoldsRow n s ((row.filter (fun p => p.1 != g)).map (substituteGuard g b)) ↔
        HoldsRow n s row := by
    constructor
    · rintro ⟨l, hl, hv⟩
      obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hl
      rw [substituteGuard_exact n s g b old hg] at hv
      exact ⟨old, (List.mem_filter.mp ho).1, hv⟩
    · rintro ⟨⟨w, off⟩, hl, hv⟩
      have hne : w ≠ g := by
        intro he
        subst w
        exact hmiss ((hguard off).mp hv ▸ hl)
      let l := substituteGuard g b (w, off)
      exact ⟨l, List.mem_map.mpr ⟨(w, off), List.mem_filter.mpr ⟨hl, by simp [hne]⟩, rfl⟩,
        by simpa [l, substituteGuard_exact n s g b (w, off) hg] using hv⟩
  unfold restrictGuard
  rw [normalize_exact]
  constructor
  · intro h row hr
    by_cases hhit : (g, !b) ∈ row
    · exact ⟨(g, !b), hhit, (hguard _).mpr rfl⟩
    · apply (hrow row hhit).mp
      apply h
      exact List.mem_filterMap.mpr ⟨row, hr, by simp [hhit]⟩
  · intro h red hred
    obtain ⟨row, hr, hh⟩ := List.mem_filterMap.mp hred
    by_cases hhit : (g, !b) ∈ row
    · simp [hhit] at hh
    · simp [hhit] at hh
      rw [← hh]
      exact (hrow row hhit).mpr (h _ hr)

private def toggleAt (s : Env) (j : Nat) : Env := fun i => if i = j then !s i else s i

private theorem dot_toggle (s : Env) (j n : Nat) (w : Word) :
    dot n (toggleAt s j) w = xor (dot n s w) (decide (j < n) && w.testBit j) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot, ih, toggleAt]
    by_cases eq : j = n
    · subst j
      simp only [Nat.lt_irrefl, Nat.lt_succ_self, decide_false, decide_true,
        Bool.false_and, Bool.true_and, ite_true, Bool.xor_false]
      cases dot n s w <;> cases w.testBit n <;> cases s n <;> rfl
    · have hne : n ≠ j := Ne.symm eq
      have hj : j < n + 1 ↔ j < n := by omega
      simp only [hne, if_false, hj]
      cases dot n s w <;> cases decide (j < n) <;>
        cases w.testBit j <;> cases w.testBit n <;> cases s n <;> rfl

theorem restrictGuard_sat (f : Formula) (n : Nat) (g : Word)
    (hg : g ≠ 0) (hp : g.log2 < n) :
    (∃ s, ModelsAffine n s f) ↔
      (∃ s, ModelsAffine n s (restrictGuard f g false)) ∨
      (∃ s, ModelsAffine n s (restrictGuard f g true)) := by
  have lift (b : Bool) (s : Env) (hm : ModelsAffine n s (restrictGuard f g b)) :
      ∃ t, ModelsAffine n t f := by
    by_cases he : dot n s g = b
    · exact ⟨s, (restrictGuard_exact f n s g b he).mp hm⟩
    · let t := toggleAt s g.log2
      have hbit := Nat.testBit_log2 hg
      have ht : dot n t g = b := by
        simp [t, dot_toggle, hp, hbit]
        cases hr : dot n s g <;> cases b <;> simp_all
      refine ⟨t, (restrictGuard_exact f n t g b ht).mp ?_⟩
      unfold restrictGuard at hm ⊢
      rw [normalize_exact] at hm ⊢
      intro row hrow
      have hs := hm row hrow
      obtain ⟨old, _, hx⟩ := List.mem_filterMap.mp hrow
      by_cases hh : (g, !b) ∈ old
      · simp [hh] at hx
      · simp [hh] at hx
        rw [← hx] at hs ⊢
        obtain ⟨l, hl, hv⟩ := hs
        obtain ⟨⟨w, offset⟩, _, hlEq⟩ := List.mem_map.mp hl
        have hzero : l.1.testBit g.log2 = false := by
          rw [← hlEq]
          by_cases hz : w.testBit g.log2 = true
          · simp [substituteGuard, hz, Nat.testBit_xor, hbit]
          · have hz' : w.testBit g.log2 = false := by simpa using hz
            simp [substituteGuard, hz']
        exact ⟨l, hl, by simpa [formValue, t, dot_toggle, hzero] using hv⟩
  constructor
  · rintro ⟨s, hs⟩
    cases h : dot n s g
    · exact Or.inl ⟨s, (restrictGuard_exact f n s g false h).mpr hs⟩
    · exact Or.inr ⟨s, (restrictGuard_exact f n s g true h).mpr hs⟩
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · exact lift false s hs
    · exact lift true s hs

private def commonGuard (row : List Form) (rest : Formula) : Option Word :=
  (row.map Prod.fst).find? fun w => rest.all fun c => c.any (fun l => l.1 == w)

abbrev Arc := Form × Form

private def negate (l : Form) : Form := (l.1, !l.2)

private def arcs : Formula → List Arc :=
  List.flatMap fun
    | [a] => [(negate a, a)]
    | [a, b] => [(negate a, b), (negate b, a)]
    | _ => []

private def reachStep (edges : List Arc) (known : List Form) : List Form :=
  (known ++ edges.filterMap (fun (a, b) => if known.contains a then some b else none)).eraseDups

private def reachable (edges : List Arc) : Nat → List Form → List Form
  | 0, known => known
  | fuel + 1, known =>
    let next := reachStep edges known
    if next.length == known.length then known else reachable edges fuel next

private def reachableMetered (edges : List Arc) : Nat → List Form → List Form × Nat
  | 0, known => (known, 0)
  | fuel + 1, known =>
    let next := reachStep edges known
    if next.length == known.length then (known, edges.length)
    else
      let (result, visits) := reachableMetered edges fuel next
      (result, edges.length + visits)

theorem reachableMetered_bound (edges : List Arc) (fuel : Nat) (initial : List Form) :
    (reachableMetered edges fuel initial).1 = reachable edges fuel initial ∧
      (reachableMetered edges fuel initial).2 ≤ fuel * edges.length := by
  induction fuel generalizing initial with
  | zero => exact ⟨rfl, by simp [reachableMetered]⟩
  | succ fuel ih =>
    simp only [reachableMetered, reachable]
    split
    · exact ⟨rfl, by rw [Nat.succ_mul]; omega⟩
    · have ht := ih (reachStep edges initial)
      cases hm : reachableMetered edges fuel (reachStep edges initial) with
      | mk result visits =>
        simp only [hm] at ht ⊢
        refine ⟨ht.1, ?_⟩
        rw [Nat.succ_mul]
        omega

theorem arcs_length_le (f : Formula) : (arcs f).length ≤ 2 * f.length := by
  induction f with
  | nil => simp [arcs]
  | cons row f ih =>
    rcases row with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp [arcs] at * <;> omega

def binarySat (f : Formula) : Bool :=
  let ws := forms f
  let edges := arcs f
  let fuel := 2 * ws.length
  let contradiction := ws.any fun w =>
    (reachable edges fuel [(w, false)]).contains (w, true) &&
      (reachable edges fuel [(w, true)]).contains (w, false)
  !contradiction

private theorem formValue_negate (n : Nat) (s : Env) (l : Form) :
    formValue n s (negate l) = !formValue n s l := by
  obtain ⟨w, off⟩ := l
  cases h : dot n s w <;> cases off <;> simp [formValue, negate, h]

private theorem arc_sound (n : Nat) (s : Env) (f : Formula) (h : ModelsAffine n s f) (a b : Form)
    (he : (a, b) ∈ arcs f) (ha : formValue n s a = true) : formValue n s b = true := by
  unfold arcs at he
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hv⟩ := h r hr
  rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp at he
  · simp at hl he
    obtain ⟨_, hb⟩ := he
    simpa [hl, hb] using hv
  · simp at hl he
    rcases he with ⟨hax, hby⟩ | ⟨hay, hbx⟩
    · rw [hby]
      rcases hl with hl | hl
      · have hf : formValue n s x = false := by
          rw [hax, formValue_negate] at ha
          simpa using ha
        rw [hl, hf] at hv
        contradiction
      · simpa [hl] using hv
    · rw [hbx]
      rcases hl with hl | hl
      · simpa [hl] using hv
      · have hf : formValue n s y = false := by
          rw [hay, formValue_negate] at ha
          simpa using ha
        rw [hl, hf] at hv
        contradiction
  · simp at he

private theorem reachable_sound (n : Nat) (s : Env) (f : Formula) (h : ModelsAffine n s f)
    (fuel : Nat) (known : List Form) (hk : ∀ l ∈ known, formValue n s l = true) :
    ∀ l ∈ reachable (arcs f) fuel known, formValue n s l = true := by
  induction fuel generalizing known with
  | zero => exact hk
  | succ fuel ih =>
    let next := (known ++ (arcs f).filterMap (fun (a, b) =>
      if known.contains a then some b else none)).eraseDups
    have hn : ∀ l ∈ next, formValue n s l = true := by
      intro l hl
      rcases List.mem_append.mp (List.mem_eraseDups.mp hl) with ho | he
      · exact hk l ho
      · obtain ⟨⟨a, b⟩, he, hr⟩ := List.mem_filterMap.mp he
        by_cases ha : a ∈ known
        · have hb : b = l := by simpa [ha] using hr
          rw [← hb]
          exact arc_sound n s f h a b he (hk a ha)
        · simp [ha] at hr
    change ∀ l ∈ (if next.length == known.length then known else reachable (arcs f) fuel next),
      formValue n s l = true
    split
    · exact hk
    · exact ih next hn

theorem binarySat_false_unsat (f : Formula) (n : Nat) (h : binarySat f = false) :
    ¬ ∃ s, ModelsAffine n s f := by
  rintro ⟨s, hs⟩
  unfold binarySat at h
  have hany : (forms f).any (fun w =>
      (reachable (arcs f) (2 * (forms f).length) [(w, false)]).contains (w, true) &&
      (reachable (arcs f) (2 * (forms f).length) [(w, true)]).contains (w, false)) = true := by
    simpa using h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hany
  have he₁ : (w, true) ∈ reachable (arcs f) (2 * (forms f).length) [(w, false)] := by
    simpa using (Bool.and_eq_true_iff.mp hw).1
  have he₂ : (w, false) ∈ reachable (arcs f) (2 * (forms f).length) [(w, true)] := by
    simpa using (Bool.and_eq_true_iff.mp hw).2
  cases he : dot n s w
  · have hok : ∀ l ∈ [(w, true)], formValue n s l = true := by
      intro l hl; simp at hl; simp [hl, formValue, he]
    have hr := reachable_sound n s f hs _ _ hok _ he₂
    simp [formValue, he] at hr
  · have hok : ∀ l ∈ [(w, false)], formValue n s l = true := by
      intro l hl; simp at hl; simp [hl, formValue, he]
    have hr := reachable_sound n s f hs _ _ hok _ he₁
    simp [formValue, he] at hr

/-- A positive graph result is checked using a concrete assignment to
    the occurring forms. Picking a value adds a unit to the graph. -/
private def binaryValues (f : Formula) (ws : List Word) : List Equation :=
  match ws with
  | [] => []
  | w :: rest =>
    let b := !binarySat ([(w, true)] :: f)
    (w, b) :: binaryValues ([(w, !b)] :: f) rest

theorem binaryValues_length (f : Formula) (ws : List Word) :
    (binaryValues f ws).length = ws.length := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih => simp [binaryValues, ih]

private def assignmentCheck (f : Formula) (values : List Equation) : Bool :=
  f.all fun row => row.any fun (w, off) => values.contains (w, !off)

def decideBinary (n : Nat) (f : Formula) : Except String Bool :=
  if binarySat f then
    let values := binaryValues f (forms f)
    if assignmentCheck f values && values.all (fun e => e.1 < 2 ^ n) &&
        (equationBasis [] values).isSome then .ok true
    else .error "Binary terminal failed its assignment check"
  else .ok false

theorem decideBinary_exact (n : Nat) (f : Formula) (b : Bool) (h : decideBinary n f = .ok b) :
    b = true ↔ ∃ s, ModelsAffine n s f := by
  cases hb : binarySat f with
  | false =>
    have hr : false = b := by simpa [decideBinary, hb] using h
    subst b
    exact ⟨by simp, fun hsat => (binarySat_false_unsat f n hb hsat).elim⟩
  | true =>
    let values := binaryValues f (forms f)
    unfold decideBinary at h
    rw [if_pos hb] at h
    change (if (assignmentCheck f values && values.all (fun e => decide (e.1 < 2 ^ n)) &&
      (equationBasis [] values).isSome) = true then Except.ok (ε := String) true
      else Except.error "Binary terminal failed its assignment check") = .ok b at h
    split at h
    · rename_i hc
      have hr : true = b := Except.ok.inj h
      subst b
      have hw : ∀ e ∈ values, e.1 < 2 ^ n := by
        simpa [List.all_eq_true] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
      obtain ⟨s, hs⟩ := (equationBasis_consistent n values hw).mp (Bool.and_eq_true_iff.mp hc).2
      refine ⟨fun _ => ⟨s, ?_⟩, fun _ => rfl⟩
      intro row hr
      have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1 row hr
      obtain ⟨⟨w, off⟩, hl, hv⟩ := List.any_eq_true.mp hrow
      have he : dot n s w = !off := hs (w, !off) (by simpa using hv)
      exact ⟨(w, off), hl, by cases off <;> simp [formValue, he]⟩
    · cases h

inductive Plan where
  | constant (verdict : Bool)
  | binary (f : Formula)
  | quotient (dimension : Nat) (f : Formula) (tree : QuotientTree)
  | product (left right : Plan) (credit : Nat) (leftRows rightRows : Formula)
  | guard (low high : Plan) (credit : Nat) (word : Word)
  deriving Repr

def Plan.accounting : Plan → Accounting.Plan
  | .constant v => .leaf v 1
  | .binary f => .leaf false (Accounting.budget f)
  | .quotient _ f _ => .leaf false (Accounting.budget f)
  | .product a b credit _ _ => .product a.accounting b.accounting credit
  | .guard a b credit _ => .guard a.accounting b.accounting credit

theorem Plan.paid_node_bound (p : Plan) (h : p.accounting.paid = true) :
    p.accounting.nodes + 1 ≤ 2 * p.accounting.credit :=
  p.accounting.nodes_le h

private inductive PlanningStep where
  | done (result : Except String (Option Plan))
  | split (left right : Formula) (join : Plan → Plan → Plan)

private def planningStep (dimension cap : Nat) (f : Formula) : PlanningStep :=
  match f with
  | [] => .done (.ok (some (.constant true)))
  | [] :: _ => .done (.ok (some (.constant false)))
  | row :: rest =>
    match components f with
    | .error msg => .done (.error msg)
    | .ok (groups, independent) =>
      let credit := Accounting.budget f
      if groups.length > 1 then
        let first := groups.head!
        let other := groups.tail.flatten
        .split first other (fun a b => .product a b credit first other)
      else if independent && f.all (fun clause => clause.length ≤ 2) then
        .done (.ok (some (.binary f)))
      else if let some g := commonGuard row rest then
        .split (restrictGuard f g false) (restrictGuard f g true) (fun a b => .guard a b credit g)
      else .done (.ok ((planQuotient f cap).map (Plan.quotient dimension f)))

private def buildPlanMetered (dimension cap : Nat) :
    Nat → Formula → Except String (Option Plan) × Nat
  | 0, _ => (.error "Planning exhausted its clause-occurrence budget", 1)
  | fuel + 1, f =>
    match planningStep dimension cap f with
    | .done result => (result, 1)
    | .split left right join =>
      if Accounting.budget left + Accounting.budget right > Accounting.budget f then
        (.error "Invalid split budget", 1)
      else
        let (a, av) := buildPlanMetered dimension cap fuel left
        match a with
        | .error msg => (.error msg, av + 1)
        | .ok a =>
          let (b, bv) := buildPlanMetered dimension cap fuel right
          (b.map (fun b => do pure (join (← a) (← b))), av + bv + 1)

private def buildPlan (dimension cap fuel : Nat) (f : Formula) : Except String (Option Plan) :=
  (buildPlanMetered dimension cap fuel f).1

/-- Resource invariant inherited from the checked quotient planner. -/
def Plan.quotientBounded (cap : Nat) : Plan → Prop
  | .constant _ | .binary _ => True
  | .quotient _ f t => t.within cap ∧ t.formula = f
  | .product a b .. | .guard a b .. => a.quotientBounded cap ∧ b.quotientBounded cap

private theorem planningStep_done_bounded (n cap : Nat) (f : Formula) (p : Plan)
    (h : planningStep n cap f = .done (.ok (some p))) : p.quotientBounded cap := by
  rcases f with _ | ⟨row, rest⟩
  · cases h
    trivial
  cases row with
  | nil =>
    cases h
    trivial
  | cons l ls =>
    unfold planningStep at h
    cases hc : components ( (l :: ls) :: rest) with
    | error msg => simp [hc] at h
    | ok info =>
      obtain ⟨groups, independent⟩ := info
      simp only [hc] at h
      split at h
      · cases h
      · split at h
        · cases h
          trivial
        · split at h
          · cases h
          · cases ht : planQuotient ((l :: ls) :: rest) cap with
            | none => simp [ht] at h
            | some t =>
              simp [ht] at h
              subst p
              exact ⟨planQuotient_within _ _ _ ht, planQuotient_formula _ _ _ ht⟩

private theorem planningStep_split_bounded (n cap : Nat) (f a b : Formula) (join : Plan → Plan → Plan)
    (h : planningStep n cap f = .split a b join) (pa pb : Plan)
    (ha : pa.quotientBounded cap) (hb : pb.quotientBounded cap) : (join pa pb).quotientBounded cap := by
  rcases f with _ | ⟨row, rest⟩
  · cases h
  cases row with
  | nil => cases h
  | cons l ls =>
    unfold planningStep at h
    cases hc : components ((l :: ls) :: rest) with
    | error msg => simp [hc] at h
    | ok info =>
      obtain ⟨groups, independent⟩ := info
      simp only [hc] at h
      split at h
      · cases h
        exact ⟨ha, hb⟩
      · split at h
        · cases h
        · split at h
          · cases h
            exact ⟨ha, hb⟩
          · cases h

theorem buildPlan_quotientBounded (n cap fuel : Nat) (f : Formula) (p : Plan)
    (h : buildPlan n cap fuel f = .ok (some p)) : p.quotientBounded cap := by
  induction fuel generalizing f p with
  | zero => cases h
  | succ fuel ih =>
    simp only [buildPlan, buildPlanMetered] at h
    cases hs : planningStep n cap f with
    | done result => exact planningStep_done_bounded n cap f p (by simpa [hs] using h)
    | split a b join =>
      simp only [hs] at h
      by_cases hc : Accounting.budget a + Accounting.budget b > Accounting.budget f
      · rw [if_pos hc] at h
        cases h
      · rw [if_neg hc] at h
        cases ha : buildPlanMetered n cap fuel a with
        | mk ra ca =>
          cases ra with
          | error msg => simp [ha] at h
          | ok pa =>
            cases hb : buildPlanMetered n cap fuel b with
            | mk rb cb =>
              cases rb with
              | error msg => simp [ha, hb, Except.map] at h
              | ok pb =>
                cases pa with
                | none => simp [ha, hb, Except.map, bind, Option.bind] at h
                | some pa =>
                  cases pb with
                  | none => simp [ha, hb, Except.map, bind, Option.bind] at h
                  | some pb =>
                    simp [ha, hb, Except.map, bind, Option.bind, pure] at h
                    subst p
                    exact planningStep_split_bounded n cap f a b join hs pa pb
                      (ih a pa (by simp [buildPlan, ha])) (ih b pb (by simp [buildPlan, hb]))

/-- Charges every recursive planner visit, including rejected and failed plans. -/
theorem buildPlan_visits_bound (dimension cap fuel : Nat) (f : Formula) :
    (buildPlanMetered dimension cap fuel f).2 + 1 ≤ 2 * Accounting.budget f := by
  have positive (f : Formula) : 1 ≤ Accounting.budget f := by
    unfold Accounting.budget
    omega
  induction fuel generalizing f with
  | zero =>
    have hp := positive f
    simp only [buildPlanMetered]
    omega
  | succ fuel ih =>
    have hp := positive f
    simp only [buildPlanMetered]
    cases planningStep dimension cap f with
    | done result => change 1 + 1 ≤ 2 * Accounting.budget f; omega
    | split a b join =>
      dsimp only
      by_cases hcredit : Accounting.budget a + Accounting.budget b > Accounting.budget f
      · rw [if_pos hcredit]
        simp
        omega
      · rw [if_neg hcredit]
        have ha := ih a
        have hb := ih b
        have hbp := positive b
        cases hl : buildPlanMetered dimension cap fuel a with
        | mk result av =>
          cases result with
          | error msg => simp only [hl] at ha ⊢; omega
          | ok result =>
            cases hr : buildPlanMetered dimension cap fuel b with
            | mk result bv => simp only [hl, hr] at ha hb ⊢; omega

def planningVisits (dimension cap : Nat) (f : Formula) : Nat :=
  (buildPlanMetered dimension cap (Accounting.budget f) f).2

theorem planningVisits_bound (dimension cap : Nat) (f : Formula) :
    planningVisits dimension cap f + 1 ≤ 2 * Accounting.budget f :=
  buildPlan_visits_bound dimension cap _ f

private def sameClauses (a b : Formula) : Bool :=
  a.all b.contains && b.all a.contains

private def formulaWidth (n : Nat) (f : Formula) : Bool :=
  f.all fun row => row.all fun l => l.1 < 2 ^ n

private def productCheck (n : Nat) (f a b : Formula) : Bool :=
  sameClauses f (a ++ b) && formulaWidth n (a ++ b) &&
    (intersection (forms a) (forms b)).isEmpty

private theorem productCheck_exact (n : Nat) (f a b : Formula)
    (h : productCheck n f a b = true) :
    (∃ s, ModelsAffine n s f) ↔ (∃ s, ModelsAffine n s a) ∧ (∃ s, ModelsAffine n s b) := by
  simp only [productCheck, sameClauses, formulaWidth, Bool.and_eq_true, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hleft, hright⟩, hwidth⟩, hsep⟩ := h
  constructor
  · rintro ⟨s, hs⟩
    have hcat : ModelsAffine n s (a ++ b) := fun r hr => hs r (hright r hr)
    exact ⟨⟨s, (modelsAffine_append n s a b).mp hcat |>.1⟩,
      ⟨s, (modelsAffine_append n s a b).mp hcat |>.2⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have hagree : ∀ w ∈ intersection (forms a) (forms b), dot n s w = dot n t w := by
      simp [hsep]
    obtain ⟨u, hu, hv⟩ := glue n s t (forms a) (forms b) hagree
    have partA : ModelsAffine n u a := (modelsAffine_congr n u s a (by
      intro r hr l hl
      by_cases hz : l.1 = 0
      · simp [hz, dot_zero]
      · exact hu _ (.generator (form_mem a r hr l hl hz)) (hwidth r (List.mem_append_left _ hr) l hl))).mpr hs
    have partB : ModelsAffine n u b := (modelsAffine_congr n u t b (by
      intro r hr l hl
      by_cases hz : l.1 = 0
      · simp [hz, dot_zero]
      · exact hv _ (.generator (form_mem b r hr l hl hz)) (hwidth r (List.mem_append_right _ hr) l hl))).mpr ht
    exact ⟨u, fun row hr => (modelsAffine_append n u a b).mpr ⟨partA, partB⟩ row (hleft row hr)⟩

/-- Interpret a plan against its input. Each branch checks that the plan
    actually carries the formula or split it is about to decide. -/
def evaluate (n : Nat) (f : Formula) : Plan → Except String Bool
  | .constant true => if f.isEmpty then .ok true else .error "Invalid true terminal"
  | .constant false => if f.contains [] then .ok false else .error "Invalid false terminal"
  | .binary rows => if rows == f then decideBinary n f else .error "Mismatched binary formula"
  | .quotient _ _ tree => decideQuotient n f tree
  | .product a b _ fa fb =>
    if productCheck n f fa fb then do
      let lhs ← evaluate n fa a
      let rhs ← evaluate n fb b
      pure (lhs && rhs)
    else .error "Invalid product split"
  | .guard a b _ g =>
    if g != 0 && decide (g.log2 < n) then do
      let lhs ← evaluate n (restrictGuard f g false) a
      let rhs ← evaluate n (restrictGuard f g true) b
      pure (lhs || rhs)
    else .error "Invalid guard split"

theorem evaluate_exact (n : Nat) (f : Formula) (p : Plan) (value : Bool)
    (h : evaluate n f p = .ok value) : value = true ↔ ∃ s, ModelsAffine n s f := by
  induction p generalizing f value with
  | constant b =>
    cases b
    · by_cases he : [] ∈ f
      · have hv : false = value := by simpa [evaluate, he] using h
        subst value
        refine ⟨by simp, ?_⟩
        rintro ⟨s, hs⟩
        obtain ⟨l, hl, _⟩ := hs [] he
        simp at hl
      · simp [evaluate, he] at h
    · cases f with
      | nil =>
        have hv : true = value := Except.ok.inj h
        subst value
        exact ⟨fun _ => ⟨fun _ => false, by simp [ModelsAffine]⟩, fun _ => rfl⟩
      | cons r rs => simp [evaluate] at h
  | binary rows =>
    by_cases he : rows = f
    · exact decideBinary_exact n f value (by simpa [evaluate, he] using h)
    · simp [evaluate, he] at h
  | quotient d rows tree => exact decideQuotient_exact n f tree value h
  | product a b credit fa fb ia ib =>
    by_cases hcheck : productCheck n f fa fb = true
    · cases ha : evaluate n fa a <;> cases hb : evaluate n fb b <;>
        simp [evaluate, hcheck, ha, hb, bind, Except.bind] at h
      rename_i x y
      have hv : (x && y) = value := Except.ok.inj h
      rw [← hv, Bool.and_eq_true, ia _ _ ha, ib _ _ hb]
      exact (productCheck_exact n f fa fb hcheck).symm
    · simp [evaluate, hcheck] at h
  | guard a b credit g ia ib =>
    by_cases hcheck : (g != 0 && decide (g.log2 < n)) = true
    · have hg : g ≠ 0 ∧ g.log2 < n := by simpa using hcheck
      cases ha : evaluate n (restrictGuard f g false) a <;>
        cases hb : evaluate n (restrictGuard f g true) b <;>
        simp only [evaluate, hcheck, if_true, ha, hb, bind, Except.bind] at h
      all_goals try (solve | cases h)
      rename_i x y
      have hv : (x || y) = value := Except.ok.inj h
      rw [← hv, Bool.or_eq_true, ia _ _ ha, ib _ _ hb]
      exact (restrictGuard_sat f n g hg.1 hg.2).symm
    · simp only [evaluate, if_neg hcheck] at h
      cases h

inductive Outcome where
  | outside
  | verdict (result : Bool) (nodes : Nat)
  deriving Repr, BEq

def runPlan (n : Nat) (f : Formula) (rootBudget : Nat) (plan : Plan) : Except String Outcome :=
  let ledger := plan.accounting
  if ledger.paid && decide (ledger.credit ≤ rootBudget) then
    match evaluate n f plan with
    | .error message => .error message
    | .ok b => .ok (.verdict b ledger.nodes)
  else .error "Unpaid plan node"

theorem runPlan_nodes_bound (n : Nat) (f : Formula) (rootBudget : Nat) (plan : Plan) (b : Bool) (nodes : Nat)
    (h : runPlan n f rootBudget plan = .ok (.verdict b nodes)) : nodes + 1 ≤ 2 * rootBudget := by
  by_cases hp : plan.accounting.paid = true
  · by_cases hc : plan.accounting.credit ≤ rootBudget
    · cases he : evaluate n f plan <;> simp [runPlan, hp, hc, he] at h
      obtain ⟨_, hn⟩ := h
      have hb := plan.paid_node_bound hp
      omega
    · simp [runPlan, hp, hc] at h
  · have hp' : plan.accounting.paid = false := by simpa using hp
    simp [runPlan, hp'] at h

theorem runPlan_exact (n : Nat) (f : Formula) (rootBudget : Nat) (plan : Plan)
    (b : Bool) (nodes : Nat) (h : runPlan n f rootBudget plan = .ok (.verdict b nodes)) :
    b = true ↔ ∃ s, ModelsAffine n s f := by
  unfold runPlan at h
  by_cases hc : (plan.accounting.paid && decide (plan.accounting.credit ≤ rootBudget)) = true
  · rw [if_pos hc] at h
    cases he : evaluate n f plan with
    | error msg => rw [he] at h; cases h
    | ok result =>
      simp [he] at h
      rw [← h.1]
      exact evaluate_exact _ _ _ _ he
  · rw [if_neg hc] at h
    cases h

def solvePreprocessed (cap : Nat) : Preprocessed → Except String Outcome
  | .contradictory => .ok (.verdict false 1)
  | .residual n f => do
    let rootBudget := Accounting.budget f
    let some plan ← buildPlan n cap rootBudget f | return .outside
    runPlan n f rootBudget plan

def solve (f : CNF) (cap : Nat) : Except String Outcome :=
  (preprocess f).bind (solvePreprocessed cap)

theorem solve_exact (f : CNF) (cap : Nat) (b : Bool) (nodes : Nat)
    (h : solve f cap = .ok (.verdict b nodes)) : b = true ↔ Sat f := by
  cases hp : preprocess f with
  | error msg => simp [solve, hp, Except.bind] at h
  | ok pre =>
    cases pre with
    | contradictory =>
      have hf : ¬ Sat f := fun hs => (preprocess_exact f _ hp).mpr hs
      simp [solve, solvePreprocessed, hp, Except.bind] at h
      simp [h.1, hf]
    | residual n rows =>
      cases he : buildPlan n cap (Accounting.budget rows) rows with
      | error msg => simp [solve, solvePreprocessed, hp, he, bind, Except.bind] at h
      | ok plan =>
        cases plan with
        | none =>
          simp [solve, solvePreprocessed, hp, he, bind, Except.bind] at h
          change Except.ok (ε := String) Outcome.outside = .ok (.verdict b nodes) at h
          cases h
        | some plan =>
          have hv : runPlan n rows (Accounting.budget rows) plan = .ok (.verdict b nodes) := by
            simpa [solve, solvePreprocessed, hp, he, bind, Except.bind] using h
          exact (runPlan_exact _ _ _ _ _ _ hv).trans (preprocess_exact f _ hp)

/-- The plan used by a non-preprocessing verdict has the same budget
    and rank invariants as the executable's planner. -/
theorem solve_plan_resources (f : CNF) (cap : Nat) (b : Bool) (nodes : Nat)
    (h : solve f cap = .ok (.verdict b nodes)) :
    (preprocess f = .ok .contradictory ∧ b = false ∧ nodes = 1) ∨
      ∃ n rows p, preprocess f = .ok (.residual n rows) ∧
        buildPlan n cap (Accounting.budget rows) rows = .ok (some p) ∧
        runPlan n rows (Accounting.budget rows) p = .ok (.verdict b nodes) ∧
        p.quotientBounded cap ∧ p.accounting.paid = true ∧ p.accounting.credit ≤ Accounting.budget rows := by
  cases hp : preprocess f with
  | error msg => simp [solve, hp, Except.bind] at h
  | ok pre =>
    cases pre with
    | contradictory =>
      left
      simp [solve, solvePreprocessed, hp, Except.bind] at h
      exact ⟨rfl, h.1, h.2.symm⟩
    | residual n rows =>
      cases he : buildPlan n cap (Accounting.budget rows) rows with
      | error msg => simp [solve, solvePreprocessed, hp, he, bind, Except.bind] at h
      | ok plan =>
        cases plan with
        | none =>
          simp [solve, solvePreprocessed, hp, he, bind, Except.bind] at h
          change Except.ok (ε := String) Outcome.outside = .ok (.verdict b nodes) at h
          cases h
        | some p =>
          have hv : runPlan n rows (Accounting.budget rows) p = .ok (.verdict b nodes) := by
            simpa [solve, solvePreprocessed, hp, he, bind, Except.bind] using h
          right
          refine ⟨n, rows, p, rfl, he, hv, buildPlan_quotientBounded _ _ _ _ _ he, ?_⟩
          by_cases hcheck : (p.accounting.paid && decide (p.accounting.credit ≤ Accounting.budget rows)) = true
          · simpa using hcheck
          · unfold runPlan at hv
            rw [if_neg hcheck] at hv
            cases hv


/-- One closure round scans the edges against the known list and
    deduplicates a list containing at most one new entry per edge. -/
private def reachRoundCharge (width known edges : Nat) : Nat :=
  8 * (known + edges + 1)^2 * (width + 2)^2

private theorem reachStep_length_le (edges : List Arc) (known : List Form) :
    (reachStep edges known).length ≤ known.length + edges.length := by
  unfold reachStep
  apply Nat.le_trans (eraseDups_length_le _)
  rw [List.length_append]
  exact Nat.add_le_add_left (List.length_filterMap_le _ _) _

private def reachableBits (width : Nat) (edges : List Arc) : Nat → List Form → List Form × Nat
  | 0, known => (known, 0)
  | fuel + 1, known =>
    let next := reachStep edges known
    let here := reachRoundCharge width known.length edges.length
    if next.length == known.length then (known, here)
    else
      let tail := reachableBits width edges fuel next
      (tail.1, here + tail.2)

theorem reachableBits_result (width : Nat) (edges : List Arc) (fuel : Nat) (known : List Form) :
    (reachableBits width edges fuel known).1 = reachable edges fuel known := by
  induction fuel generalizing known with
  | zero => rfl
  | succ fuel ih =>
    simp only [reachableBits, reachable]
    split
    · rfl
    · exact ih _

private theorem reachRoundCharge_mono (width : Nat) {a b c d : Nat} (h₁ : a ≤ b) (h₂ : c ≤ d) :
    reachRoundCharge width a c ≤ reachRoundCharge width b d :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))

theorem reachableBits_bound (width : Nat) (edges : List Arc) (fuel : Nat) (known : List Form) :
    (reachableBits width edges fuel known).2 ≤
      fuel * reachRoundCharge width (known.length + fuel * edges.length) edges.length := by
  induction fuel generalizing known with
  | zero => simp [reachableBits]
  | succ fuel ih =>
    let step := reachRoundCharge width (known.length + (fuel + 1) * edges.length) edges.length
    have hstep : reachRoundCharge width known.length edges.length ≤ step :=
      reachRoundCharge_mono width (Nat.le_add_right _ _) (Nat.le_refl _)
    have hnext : (reachStep edges known).length + fuel * edges.length ≤
        known.length + (fuel + 1) * edges.length := by
      have hl := reachStep_length_le edges known
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have ht : (reachableBits width edges fuel (reachStep edges known)).2 ≤ fuel * step :=
      Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (reachRoundCharge_mono width hnext (Nat.le_refl _)))
    change (reachableBits width edges (fuel + 1) known).2 ≤ (fuel + 1) * step
    rw [Nat.add_mul, Nat.one_mul]
    simp only [reachableBits]
    split <;> omega

private def graphConflictBits (width : Nat) (edges : List Arc) (fuel : Nat) (w : Word) : Bool × Nat :=
  let first := reachableBits width edges fuel [(w, false)]
  let memberCharge := reachRoundCharge width (1 + fuel * edges.length) edges.length
  if first.1.contains (w, true) then
    let second := reachableBits width edges fuel [(w, true)]
    (second.1.contains (w, false), first.2 + second.2 + 2 * memberCharge)
  else (false, first.2 + memberCharge)

private theorem graphConflictBits_result (width : Nat) (edges : List Arc) (fuel : Nat) (w : Word) :
    (graphConflictBits width edges fuel w).1 =
      ((reachable edges fuel [(w, false)]).contains (w, true) &&
        (reachable edges fuel [(w, true)]).contains (w, false)) := by
  cases h : (reachable edges fuel [(w, false)]).contains (w, true) <;>
    simp only [graphConflictBits, reachableBits_result, h, Bool.false_eq_true, if_false,
      if_true, Bool.false_and, Bool.true_and]

private theorem graphConflictBits_cost (width : Nat) (edges : List Arc) (fuel : Nat) (w : Word) :
    (graphConflictBits width edges fuel w).2 ≤
      (2 * (fuel + 1)) * reachRoundCharge width (1 + fuel * edges.length) edges.length := by
  let step := reachRoundCharge width (1 + fuel * edges.length) edges.length
  have h₁ : (reachableBits width edges fuel [(w, false)]).2 ≤ fuel * step :=
    reachableBits_bound width edges fuel [(w, false)]
  have h₂ : (reachableBits width edges fuel [(w, true)]).2 ≤ fuel * step :=
    reachableBits_bound width edges fuel [(w, true)]
  change _ ≤ 2 * (fuel + 1) * step
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
  simp only [graphConflictBits]
  split <;> omega

private def firstGraphConflict (width : Nat) (edges : List Arc) (fuel : Nat) : List Word → Bool × Nat
  | [] => (false, 0)
  | w :: ws =>
    let here := graphConflictBits width edges fuel w
    if here.1 then (true, here.2)
    else
      let tail := firstGraphConflict width edges fuel ws
      (tail.1, here.2 + tail.2)

private theorem firstGraphConflict_result (width : Nat) (edges : List Arc) (fuel : Nat)
    (ws : List Word) :
    (firstGraphConflict width edges fuel ws).1 = ws.any (fun w =>
      (reachable edges fuel [(w, false)]).contains (w, true) &&
        (reachable edges fuel [(w, true)]).contains (w, false)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [firstGraphConflict, List.any_cons, ← graphConflictBits_result width edges fuel w]
    cases h : (graphConflictBits width edges fuel w).1 <;>
      simp only [Bool.false_eq_true, if_false, if_true, Bool.false_or, Bool.true_or, ih]

private theorem firstGraphConflict_cost (width : Nat) (edges : List Arc) (fuel : Nat)
    (ws : List Word) :
    (firstGraphConflict width edges fuel ws).2 ≤
      ws.length * ((2 * (fuel + 1)) * reachRoundCharge width (1 + fuel * edges.length) edges.length) := by
  induction ws with
  | nil => simp [firstGraphConflict]
  | cons w ws ih =>
    have h := graphConflictBits_cost width edges fuel w
    simp only [firstGraphConflict, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

/-- The implication-graph search with comparison and list-scan charges.
    Constructing the initial form and edge lists is accounted separately. -/
def binarySatSearchCounted (width : Nat) (f : Formula) : Bool × Nat :=
  let ws := forms f
  let c := firstGraphConflict width (arcs f) (2 * ws.length) ws
  (!c.1, c.2)

theorem binarySatSearchCounted_result (width : Nat) (f : Formula) :
    (binarySatSearchCounted width f).1 = binarySat f := by
  simp only [binarySatSearchCounted, firstGraphConflict_result, binarySat]

theorem binarySatSearchCounted_cost (width : Nat) (f : Formula) :
    (binarySatSearchCounted width f).2 ≤
      let v := (forms f).length
      let m := f.length
      v * (2 * (2 * v + 1) * (8 * (2 + 4 * v * m + 2 * m)^2 * (width + 2)^2)) := by
  let v := (forms f).length
  let m := f.length
  have he := arcs_length_le f
  have hm := Nat.mul_le_mul_left (2 * v) he
  have hr := reachRoundCharge_mono width
    (Nat.add_le_add_left hm 1) he
  apply Nat.le_trans (firstGraphConflict_cost width (arcs f) (2 * v) (forms f))
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.le_trans hr
  unfold reachRoundCharge
  have h : 1 + 2 * v * (2 * f.length) + 2 * f.length + 1 = 2 + 4 * v * m + 2 * m := by
    dsimp only [m]
    have hmul : 2 * v * (2 * f.length) = 4 * v * f.length := by
      change 2 * v * (2 * f.length) = (2 * 2) * v * f.length
      ac_rfl
    omega
  rw [h]
  exact Nat.le_refl _


private theorem mass_bounds_sizes (f : Formula) :
    (forms f).length ≤ Accounting.mass f ∧ f.length ≤ Accounting.mass f := by
  have h (rows : Formula) :
      (rows.flatMap fun row => row.map Prod.fst).length ≤ Accounting.mass rows ∧
        rows.length ≤ Accounting.mass rows := by
    induction rows with
    | nil => simp [Accounting.mass]
    | cons r rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Accounting.mass]
      omega
  exact ⟨Nat.le_trans (eraseDups_length_le _) (Nat.le_trans (List.length_filter_le ..) (h f).1),
    (h f).2⟩

def binarySearchLimit (width mass : Nat) : Nat :=
  mass * (2 * (2 * mass + 1) * (8 * (2 + 4 * mass * mass + 2 * mass)^2 * (width + 2)^2))

private theorem binarySatSearchCounted_mass (width : Nat) (f : Formula) (mass : Nat)
    (h : Accounting.mass f ≤ mass) :
    (binarySatSearchCounted width f).2 ≤ binarySearchLimit width mass := by
  obtain ⟨hv, hm⟩ := mass_bounds_sizes f
  have hv' := Nat.le_trans hv h
  have hm' := Nat.le_trans hm h
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hv') hm'
  have h₂ := Nat.mul_le_mul_left 2 hm'
  unfold binarySearchLimit
  apply Nat.le_trans (binarySatSearchCounted_cost width f)
  exact Nat.mul_le_mul hv' (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2))))

private def binaryValuesSearchCounted (width : Nat) (f : Formula) :
    List Word → List Equation × Nat
  | [] => ([], 0)
  | w :: rest =>
    let tried := binarySatSearchCounted width ([(w, true)] :: f)
    let value := !tried.1
    let tail := binaryValuesSearchCounted width ([(w, !value)] :: f) rest
    ((w, value) :: tail.1, tried.2 + tail.2)

private theorem binaryValuesSearchCounted_result (width : Nat) (f : Formula) (ws : List Word) :
    (binaryValuesSearchCounted width f ws).1 = binaryValues f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    simp only [binaryValuesSearchCounted, binaryValues, binarySatSearchCounted_result, ih]

private theorem binaryValuesSearchCounted_cost (width : Nat) (f : Formula) (ws : List Word)
    (mass : Nat) (h : Accounting.mass f + 2 * ws.length ≤ mass) :
    (binaryValuesSearchCounted width f ws).2 ≤ ws.length * binarySearchLimit width mass := by
  induction ws generalizing f with
  | nil => simp [binaryValuesSearchCounted]
  | cons w ws ih =>
    let tried := binarySatSearchCounted width ([(w, true)] :: f)
    have hc := binarySatSearchCounted_mass width ([(w, true)] :: f) mass (by
      simp only [Accounting.mass, List.length_nil, List.length_cons] at *
      omega)
    have ht := ih ([(w, !(!tried.1))] :: f) (by
      simp only [Accounting.mass, List.length_nil, List.length_cons] at *
      omega)
    simp only [binaryValuesSearchCounted, List.length_cons, Nat.add_mul, Nat.one_mul]
    change tried.2 ≤ binarySearchLimit width mass at hc
    change tried.2 + (binaryValuesSearchCounted width ([(w, !(!tried.1))] :: f) ws).2 ≤ _
    omega

/-- Meter the original binary branch through the initial graph search and
    every follow-up search for assignment extraction. The final assignment
    checks have separate accounts. -/
def decideBinarySearchCounted (width : Nat) (f : Formula) : Except String Bool × Nat :=
  let tried := binarySatSearchCounted width f
  if tried.1 then
    let chosen := binaryValuesSearchCounted width f (forms f)
    let result := if assignmentCheck f chosen.1 && chosen.1.all (fun e => e.1 < 2 ^ width) &&
        (equationBasis [] chosen.1).isSome then .ok true
      else .error "Binary terminal failed its assignment check"
    (result, tried.2 + chosen.2)
  else (.ok false, tried.2)

theorem decideBinarySearchCounted_result (width : Nat) (f : Formula) :
    (decideBinarySearchCounted width f).1 = decideBinary width f := by
  simp only [decideBinarySearchCounted, decideBinary, binarySatSearchCounted_result,
    binaryValuesSearchCounted_result]
  split <;> rfl

theorem decideBinarySearchCounted_cost (width : Nat) (f : Formula) :
    (decideBinarySearchCounted width f).2 ≤
      (Accounting.mass f + 1) * binarySearchLimit width (3 * Accounting.mass f) := by
  have h := (mass_bounds_sizes f).1
  let mass := 3 * Accounting.mass f
  let step := binarySearchLimit width mass
  have ht : (binarySatSearchCounted width f).2 ≤ step :=
    binarySatSearchCounted_mass width f mass (by dsimp [mass]; omega)
  have hb := binaryValuesSearchCounted_cost width f (forms f) mass (by dsimp [mass]; omega)
  change (binaryValuesSearchCounted width f (forms f)).2 ≤ (forms f).length * step at hb
  have hmax : (forms f).length * step ≤ Accounting.mass f * step := Nat.mul_le_mul_right _ h
  change _ ≤ (Accounting.mass f + 1) * step
  rw [Nat.add_mul, Nat.one_mul]
  simp only [decideBinarySearchCounted]
  split <;> omega


private theorem binarySearchLimit_mono {w₁ w₂ m₁ m₂ : Nat}
    (hw : w₁ ≤ w₂) (hm : m₁ ≤ m₂) :
    binarySearchLimit w₁ m₁ ≤ binarySearchLimit w₂ m₂ := by
  have hquad := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) hm
  have hlin := Nat.mul_le_mul_left 2 hm
  unfold binarySearchLimit
  exact Nat.mul_le_mul hm (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2))
      (Nat.pow_le_pow_left (by omega) 2)))

/-- Sum the graph-search charges of every binary terminal, including those
that may be bypassed by evaluation's short-circuit branches. -/
def Plan.binarySearchCost (width : Nat) : Plan → Nat
  | .constant _ | .quotient .. => 0
  | .binary f => (decideBinarySearchCounted width f).2
  | .product a b .. | .guard a b .. => a.binarySearchCost width + b.binarySearchCost width

def binaryPlanUnitLimit (width budget : Nat) : Nat :=
  2 * binarySearchLimit width (3 * budget)

theorem Plan.binarySearchCost_le (p : Plan) (width widthLimit budget : Nat)
    (hw : width ≤ widthLimit) (hp : p.accounting.paid = true)
    (hb : p.accounting.credit ≤ budget) :
    p.binarySearchCost width ≤ p.accounting.credit * binaryPlanUnitLimit widthLimit budget := by
  induction p with
  | constant => simp [binarySearchCost]
  | quotient => simp [binarySearchCost]
  | binary f =>
    have hm : Accounting.mass f ≤ Accounting.budget f := Nat.le_max_right _ _
    have hpos : 1 ≤ Accounting.budget f := Nat.le_max_left _ _
    have hbudget : Accounting.budget f ≤ budget := hb
    have hc := binarySearchLimit_mono hw (Nat.mul_le_mul_left 3 (Nat.le_trans hm hbudget))
    change (decideBinarySearchCounted width f).2 ≤
      Accounting.budget f * (2 * binarySearchLimit widthLimit (3 * budget))
    rw [← Nat.mul_assoc, Nat.mul_comm (Accounting.budget f) 2]
    exact Nat.le_trans (decideBinarySearchCounted_cost width f)
      (Nat.mul_le_mul (by omega) hc)
  | product a b credit fa fb ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hp
    have ha := ia hp.1.1 (by change credit ≤ budget at hb; omega)
    have hb' := ib hp.1.2 (by change credit ≤ budget at hb; omega)
    change a.binarySearchCost width + b.binarySearchCost width ≤ credit * _
    exact Nat.le_trans (Nat.add_le_add ha hb')
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hp.2)
  | guard a b credit word ia ib =>
    simp only [Plan.accounting, Accounting.Plan.paid, Bool.and_eq_true, decide_eq_true_eq] at hp
    have ha := ia hp.1.1 (by change credit ≤ budget at hb; omega)
    have hb' := ib hp.1.2 (by change credit ≤ budget at hb; omega)
    change a.binarySearchCost width + b.binarySearchCost width ≤ credit * _
    exact Nat.le_trans (Nat.add_le_add ha hb')
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hp.2)



/-- Retain the actual planner result and its attempted-node count. -/
def planResidualCounted (n cap : Nat) (rows : Formula) : Except String (Option Plan) × Nat :=
  buildPlanMetered n cap (Accounting.budget rows) rows

theorem planResidualCounted_visits (n cap : Nat) (rows : Formula) :
    (planResidualCounted n cap rows).2 + 1 ≤ 2 * Accounting.budget rows :=
  planningVisits_bound n cap rows

theorem planResidualCounted_quotientBounded (n cap : Nat) (rows : Formula) (p : Plan)
    (h : (planResidualCounted n cap rows).1 = .ok (some p)) :
    p.quotientBounded cap :=
  buildPlan_quotientBounded _ _ _ _ _ h

theorem solvePreprocessed_residual (cap n : Nat) (rows : Formula) :
    solvePreprocessed cap (.residual n rows) =
      (planResidualCounted n cap rows).1.bind (fun opt =>
        match opt with
        | none => .ok .outside
        | some p => runPlan n rows (Accounting.budget rows) p) := by
  unfold solvePreprocessed planResidualCounted buildPlan
  cases h : (buildPlanMetered n cap (Accounting.budget rows) rows).1 with
  | error => simp [h, Except.bind, bind]
  | ok opt => cases opt <;> simp [h, Except.bind, bind, pure, Except.pure]



private def buildPlanWork (n cap : Nat) (charge : Formula → Nat) : Nat → Formula → Nat
  | 0, _ => 0
  | fuel + 1, f =>
    charge f + match planningStep n cap f with
    | .done _ => 0
    | .split a b _ =>
      if Accounting.budget a + Accounting.budget b > Accounting.budget f then 0
      else
        let left := buildPlanWork n cap charge fuel a
        match (buildPlanMetered n cap fuel a).1 with
        | .error _ => left
        | .ok _ => left + buildPlanWork n cap charge fuel b

private theorem buildPlanWork_le (n cap : Nat) (charge : Formula → Nat) (fuel : Nat)
    (f : Formula) (budget unit : Nat) (hb : Accounting.budget f ≤ budget)
    (hc : ∀ rows, Accounting.budget rows ≤ budget → charge rows ≤ unit) :
    buildPlanWork n cap charge fuel f ≤ (buildPlanMetered n cap fuel f).2 * unit := by
  induction fuel generalizing f with
  | zero => simp [buildPlanWork]
  | succ fuel ih =>
    have hf := hc f hb
    simp only [buildPlanWork, buildPlanMetered]
    cases planningStep n cap f with
    | done result => simp [hf]
    | split a b join =>
      dsimp only
      by_cases h : Accounting.budget a + Accounting.budget b > Accounting.budget f
      · simp [h, hf]
      · rw [if_neg h, if_neg h]
        have ha := ih a (by omega)
        have hb' := ih b (by omega)
        cases hl : buildPlanMetered n cap fuel a with
        | mk outcome leftVisits =>
          cases outcome with
          | error msg =>
            simp only [hl, Nat.add_mul, Nat.one_mul] at ha ⊢
            omega
          | ok left =>
            cases hr : buildPlanMetered n cap fuel b with
            | mk outcome rightVisits =>
              simp only [hl, hr, Nat.add_mul, Nat.one_mul] at ha hb' ⊢
              omega

/-- Reserve a local charge at each planner state actually visited. The
local charge may conservatively reserve work for operations skipped by
the state's decision, and rejected children are unvisited. -/
def planningWork (n cap : Nat) (charge : Formula → Nat) (rows : Formula) : Nat :=
  buildPlanWork n cap charge (Accounting.budget rows) rows

theorem planningWork_le (n cap : Nat) (charge : Formula → Nat) (rows : Formula) (budget unit : Nat)
    (hb : Accounting.budget rows ≤ budget)
    (hc : ∀ f, Accounting.budget f ≤ budget → charge f ≤ unit) :
    planningWork n cap charge rows ≤ 2 * budget * unit := by
  have hv := planningVisits_bound n cap rows
  have hmax : planningVisits n cap rows ≤ 2 * budget := by omega
  exact Nat.le_trans (buildPlanWork_le n cap charge _ rows budget unit hb hc)
    (Nat.mul_le_mul_right _ hmax)


end GuardedPooling.Affine
