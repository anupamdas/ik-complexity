import IK.Interpolation
/-! Boolean combinations of pure IPC forcing tests, in disjunctive
normal form. Universal closure above a point is a pure IPC formula. -/
namespace IK.Uniform
open F IPC
variable {α β : Type}

abbrev Probe (α : Type) := List (Pure α × Pure α)
namespace Probe
def sat (t : Probe α) (M : Model α) (x : M.W) :=
  ∃ q ∈ t, M.sat q.1.val x ∧ ¬M.sat q.2.val x

def tt : Pure α := ⟨top,rfl⟩
def ff : Pure α := ⟨bot,rfl⟩
def union (a b : Pure α) : Pure α :=
  ⟨disj a.val b.val,by simp [md,a.property,b.property]⟩
def inter (a b : Pure α) : Pure α :=
  ⟨conj a.val b.val,by simp [md,a.property,b.property]⟩
def yes : Probe α := [(tt,ff)]
def no : Probe α := []
def holds (a : Pure α) : Probe α := [(a,ff)]
def misses (a : Pure α) : Probe α := [(tt,a)]
def atomQ (a : α) := holds (α:=α) ⟨atom a,rfl⟩
def either (p q : Probe α) := p ++ q
def both (p q : Probe α) := Profiles.cross
  (fun t u => (inter t.1 u.1, union t.2 u.2)) p q
def neg : Probe α → Probe α
 | [] => yes
 | t::l => both (either (misses t.1) (holds t.2)) (neg l)
def cond (b : Prop) [Decidable b] : Probe α := if b then yes else no
def every (l : List β) (f : β → Probe α) : Probe α :=
  l.foldr (fun b t => both (f b) t) yes
def anyOf (l : List β) (f : β → Probe α) : Probe α :=
  l.foldr (fun b t => either (f b) t) no

def exclude (p : Probe α) : Pure α :=
  ⟨meet (p.map fun t => impl t.1.val t.2.val),by
    apply Nat.eq_zero_of_le_zero
    apply meet_depth
    intro b m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    simp [md,t.1.property,t.2.property]⟩
def always (p : Probe α) : Pure α := exclude (neg p)
def above (p : Probe α) : Probe α := holds (always p)
def later (p : Probe α) : Probe α := misses (exclude p)

variable {M : Model α} {x : M.W} {p q : Probe α}
theorem hit : sat (yes : Probe α) M x :=
  ⟨_,List.mem_cons_self,M.always,id⟩
@[simp] theorem miss : ¬sat (no : Probe α) M x := by simp [sat,no]
@[simp] theorem pos (a : Pure α) : sat (holds a) M x ↔ M.sat a.val x := by
  simp [sat,holds,ff,Model.sat]
@[simp] theorem absent (a : Pure α) : sat (misses a) M x ↔ ¬M.sat a.val x := by
  simp [sat,misses,tt,show M.sat top x from M.always]
@[simp] theorem atom_iff (a : α) : sat (atomQ a) M x ↔ M.V a x :=
  pos _
@[simp] theorem disjoin : sat (either p q) M x ↔ sat p M x ∨ sat q M x := by
  simp only [sat,either,List.mem_append]
  constructor
  · rintro ⟨a,(t|t),b⟩
    · exact .inl ⟨a,t,b⟩
    · exact .inr ⟨a,t,b⟩
  · rintro (⟨a,t,b⟩|⟨a,t,b⟩)
    · exact ⟨a,.inl t,b⟩
    · exact ⟨a,.inr t,b⟩
@[simp] theorem conjoin : sat (both p q) M x ↔ sat p M x ∧ sat q M x := by
  constructor
  · rintro ⟨a,t,d,c⟩
    obtain ⟨b,h,e⟩ := List.mem_flatMap.mp t
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp e
    exact ⟨⟨b,h,d.1,fun v => c (.inl v)⟩,w,j,d.2,fun v => c (.inr v)⟩
  · rintro ⟨⟨a,t,d,c⟩,b,r,h,e⟩
    exact ⟨_,Profiles.cross_mem _ t r,⟨d,h⟩,fun v => v.elim c e⟩
@[simp] theorem negate : sat (neg p) M x ↔ ¬sat p M x := by
  induction p with
  | nil => exact iff_of_true hit miss
  | cons a l ih =>
    rw [neg,conjoin,disjoin,absent,pos,ih]
    simp only [sat,List.mem_cons]
    constructor
    · rintro ⟨u,v⟩ ⟨t,(rfl|m),s⟩
      · exact u.elim (fun h => h s.1) s.2
      · exact v ⟨_,m,s⟩
    · intro h
      refine ⟨?_,fun ⟨t,m,s⟩ => h ⟨_,.inr m,s⟩⟩
      by_cases g : M.sat a.1.val x
      · exact .inr (Classical.byContradiction fun n => h ⟨_,.inl rfl,g,n⟩)
      · exact .inl g

@[simp] theorem condition {b : Prop} [Decidable b] : sat (cond b) M x ↔ b := by
  unfold cond
  split
  · next t => exact iff_of_true hit t
  · next t => exact iff_of_false miss t
@[simp] theorem all (l : List β) (f : β → Probe α) :
    sat (every l f) M x ↔ ∀ b ∈ l, sat (f b) M x := by
  induction l with
  | nil => exact iff_of_true hit (by simp)
  | cons b l ih =>
    rw [List.forall_mem_cons,← ih,← conjoin]; exact Iff.rfl
@[simp] theorem existsOf (l : List β) (f : β → Probe α) :
    sat (anyOf l f) M x ↔ ∃ b ∈ l, sat (f b) M x := by
  induction l with
  | nil => exact iff_of_false miss (by simp)
  | cons b l ih =>
    change sat (either (f b) (anyOf l f)) M x ↔ _
    rw [disjoin,ih]; simp

theorem excluded : M.sat (exclude p).val x ↔ ∀ y, M.le x y → ¬ sat p M y := by
  simp only [exclude,meet_sat]
  constructor
  · rintro h y l ⟨a,g,b,n⟩
    exact n (h _ (List.mem_map_of_mem (f:=fun a => impl a.1.val a.2.val) g) y l b)
  · intro h b t
    obtain ⟨a,g,rfl⟩ := List.mem_map.mp t
    exact fun y l v => Classical.byContradiction fun n => h y l ⟨a,g,v,n⟩
theorem always_iff : M.sat (always p).val x ↔ ∀ y, M.le x y → sat p M y := by
  simp [always,excluded]
@[simp] theorem above_iff : sat (above p) M x ↔ ∀ y, M.le x y → sat p M y :=
  (pos _).trans always_iff
@[simp] theorem later_iff : sat (later p) M x ↔ ∃ y, M.le x y ∧ sat p M y := by
  rw [later,absent,excluded]
  constructor
  · intro h
    exact Classical.byContradiction fun n => h fun y l t => n ⟨y,l,t⟩
  · exact fun ⟨y,l,t⟩ e => e y l t
end Probe
end IK.Uniform
