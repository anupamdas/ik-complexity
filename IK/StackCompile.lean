import IK.StackSyntax
/-!
Closure of program counters and registers is computed statically.
A control is a command with its suspended continuation. The register
none is an empty dummy stack used to encode a no-op by an empty pop.
-/
namespace IK.Resource.Stack.Code
namespace Op
def names : Op → List Nat
 | .skip => []
 | .push r _ => [r]
 | .seq a b => names a ++ names b
 | .loop r a b => r::(names a ++ names b)

def labels : Op → List Op → List (List Op)
 | .skip,l => [.skip::l]
 | .push r b,l => [.push r b::l]
 | .seq a b,l => (.seq a b::l)::(labels a (b::l) ++ labels b l)
 | .loop r a b,l =>
   let u := .loop r a b::l
   u::(labels a u ++ labels b u)

theorem start (a : Op) (l) : a::l ∈ a.labels l := by cases a <;> simp [labels]

variable (p : Op)
abbrev Ctrl := {x : List Op // x ∈ []::p.labels []}
abbrev Reg := Option {i : Nat // i ∈ 0::p.names}

def entry (l : List Op) : p.Ctrl :=
  if h : l ∈ []::p.labels [] then ⟨l,h⟩ else ⟨[],List.mem_cons_self⟩
def slot (i : Nat) : p.Reg :=
  if h : i ∈ 0::p.names then some ⟨i,h⟩ else none

def store (s : Mem) : Store p.Reg
 | none => []
 | some r => s r.val

def next (l : p.Ctrl) (x : Column p.Reg) : p.Ctrl × Cmd p.Reg :=
  match l.val with
  | [] => (p.entry [],none,none)
  | .skip::k => (p.entry k,none,none)
  | .push r b::k => (p.entry k,p.slot r,some b)
  | .seq a b::k => (p.entry (a::b::k),none,none)
  | .loop r a b::k =>
    match x (p.slot r) with
    | none => (p.entry k,p.slot r,none)
    | some c => (p.entry (branch a b c::.loop r a b::k),p.slot r,none)

def machine : Program p.Ctrl p.Reg where
  states := ([]::p.labels []).attach
  allQ := by intro q; exact List.mem_attach _ _
  regs := none::(0::p.names).attach.map some
  allR := by
    rintro (_|q)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_attach _ _))
  init := p.entry [p]
  input := p.slot 0
  stop := fun q => if q.val.isEmpty then some true else none
  next := p.next

variable {p}
theorem at_label {l} (e : l ∈ []::p.labels []) : (p.entry l).val = l := by
  simp [entry,e]
theorem at_slot {r} (e : r ∈ 0::p.names) (s) : p.store s (p.slot r) = s r := by
  simp [slot,e,store]
theorem idle (p : Op) (s) : edit (p.store s) (none,none) = p.store s := by
  funext r; cases r <;> simp [edit,store]
theorem pop {r} (e : r ∈ 0::p.names) (s) :
    edit (p.store s) (p.slot r,none) = p.store (set s r (s r).tail) := by
  funext i
  cases i with
  | none => simp [slot,e,store,edit]
  | some j =>
    by_cases h : j.val = r
    · subst r; simp [slot,e,store,edit]
    · simp [slot,e,store,edit,Subtype.ext_iff,h]
theorem add_bit {r} (e : r ∈ 0::p.names) (s b) :
    edit (p.store s) (p.slot r,some b) = p.store (set s r (b::s r)) := by
  funext i
  cases i with
  | none => simp [slot,e,store,edit]
  | some j =>
    by_cases h : j.val = r
    · subst r; simp [slot,e,store,edit]
    · simp [slot,e,store,edit,Subtype.ext_iff,h]

structure Inside (p a : Op) (l : List Op) : Prop where
  labels : a.labels l ⊆ []::p.labels []
  slots : a.names ⊆ 0::p.names

variable {a b : Op} {l : List Op} {r : Nat}
theorem Inside.counter (h : Inside p a l) : (p.entry (a::l)).val = a::l :=
  at_label (h.labels (a.start l))

theorem Inside.split (h : Inside p (.seq a b) l) : Inside p a (b::l) ∧ Inside p b l := by
  obtain ⟨g,f⟩ := h
  simp only [Op.labels,names,List.cons_subset,List.append_subset] at g f
  exact ⟨⟨g.2.1,f.1⟩,⟨g.2.2,f.2⟩⟩

theorem Inside.loop (h : Inside p (.loop r a b) l) :
    r ∈ 0::p.names ∧ ∀ c, Inside p (branch a b c) (.loop r a b::l) := by
  obtain ⟨g,f⟩ := h
  simp only [Op.labels,names,List.cons_subset,List.append_subset] at g f
  exact ⟨f.1,by rintro (_|_); exact ⟨g.2.1,f.2.1⟩; exact ⟨g.2.2,f.2.2⟩⟩
end Op
end IK.Resource.Stack.Code
