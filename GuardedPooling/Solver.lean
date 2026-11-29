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

private def reachable (edges : List Arc) : Nat → List Form → List Form
  | 0, known => known
  | fuel + 1, known =>
    let next := (known ++ edges.filterMap (fun (a, b) =>
      if known.contains a then some b else none)).eraseDups
    if next.length == known.length then known else reachable edges fuel next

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

inductive Plan where
  | constant (verdict : Bool)
  | binary (f : Formula)
  | quotient (dimension : Nat) (f : Formula) (tree : QuotientTree)
  | product (left right : Plan) (credit : Nat)
  | guard (low high : Plan) (credit : Nat)
  deriving Repr

def Plan.accounting : Plan → Accounting.Plan
  | .constant v => .leaf v 1
  | .binary f => .leaf false (Accounting.budget f)
  | .quotient _ _ _ => .leaf false 1
  | .product a b credit => .product a.accounting b.accounting credit
  | .guard a b credit => .guard a.accounting b.accounting credit

theorem Plan.paid_node_bound (p : Plan) (h : p.accounting.paid = true) :
    p.accounting.nodes + 1 ≤ 2 * p.accounting.credit :=
  p.accounting.nodes_le h

private def buildPlan (dimension cap : Nat) : Nat → Formula → Except String (Option Plan)
  | 0, _ => .error "Planning exhausted its clause-occurrence budget"
  | fuel + 1, f => do
    match f with
    | [] => return some (.constant true)
    | [] :: _ => return some (.constant false)
    | row :: rest =>
      let credit := Accounting.budget f
      let (groups, independent) ← components f
      if groups.length > 1 then
        let first := groups.head!
        let other := groups.tail.flatten
        if Accounting.budget first + Accounting.budget other > credit then
          throw "Component split exceeds its parent budget"
        let a ← buildPlan dimension cap fuel first
        let b ← buildPlan dimension cap fuel other
        return do pure (.product (← a) (← b) credit)
      if independent && f.all (fun clause => clause.length ≤ 2) then
        return some (.binary f)
      if let some g := commonGuard row rest then
        let low := restrictGuard f g false
        let high := restrictGuard f g true
        if Accounting.budget low + Accounting.budget high > credit then
          throw "Guard split exceeds its parent budget"
        let a ← buildPlan dimension cap fuel low
        let b ← buildPlan dimension cap fuel high
        return do pure (.guard (← a) (← b) credit)
      return (planQuotient f cap).map (Plan.quotient dimension f)

def evaluate : Plan → Except String Bool
  | .constant b => .ok b
  | .binary f => .ok (binarySat f)
  | .quotient n f tree => decideQuotient n f tree
  | .product a b _ => do
    let lhs ← evaluate a
    let rhs ← evaluate b
    pure (lhs && rhs)
  | .guard a b _ => do
    let lhs ← evaluate a
    let rhs ← evaluate b
    pure (lhs || rhs)

inductive Outcome where
  | outside
  | verdict (result : Bool) (nodes : Nat)
  deriving Repr, BEq

def runPlan (rootBudget : Nat) (plan : Plan) : Except String Outcome :=
  let ledger := plan.accounting
  if ledger.paid && decide (ledger.credit ≤ rootBudget) then
    match evaluate plan with
    | .error message => .error message
    | .ok b => .ok (.verdict b ledger.nodes)
  else .error "Unpaid plan node"

theorem runPlan_nodes_bound (rootBudget : Nat) (plan : Plan) (b : Bool) (nodes : Nat)
    (h : runPlan rootBudget plan = .ok (.verdict b nodes)) : nodes + 1 ≤ 2 * rootBudget := by
  by_cases hp : plan.accounting.paid = true
  · by_cases hc : plan.accounting.credit ≤ rootBudget
    · cases he : evaluate plan <;> simp [runPlan, hp, hc, he] at h
      obtain ⟨_, hn⟩ := h
      have hb := plan.paid_node_bound hp
      omega
    · simp [runPlan, hp, hc] at h
  · have hp' : plan.accounting.paid = false := by simpa using hp
    simp [runPlan, hp'] at h

def solve (f : CNF) (cap : Nat) : Except String Outcome := do
  match ← preprocess f with
  | .contradictory => return .verdict false 1
  | .residual n f =>
    let rootBudget := Accounting.budget f
    let some plan ← buildPlan n cap rootBudget f | return .outside
    runPlan rootBudget plan

end GuardedPooling.Affine
