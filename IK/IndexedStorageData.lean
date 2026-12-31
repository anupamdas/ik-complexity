import IK.IndexedEncode
import IK.IndexedRuntime

/-!
Space accounting for the concrete instruction set.

The size of a tree, list or command is its fully expanded constructor
size. In particular a natural number x contributes x, before charging
the tag and the fields of the surrounding constructor. This also handles
copying: a subtree shared by two occurrences is counted at both.

At level i in the call tree put N = n + 3 + i, where n is the table
length. During construction, the continuation, trees already produced,
and the label being selected share one quadratic budget. A path can
contain up to N trees, each of quadratic size.
-/
namespace IK.Indexed.Store
open IndexedZero

variable {N M : Nat} {u : Input}

def width (N : Nat) := (N+8)*(N+8)

theorem width_low (N : Nat) : 2*N+8 ≤ width N := by
  rw [width,Nat.add_mul,Nat.mul_add]
  omega

theorem width_next (N : Nat) : width (N+1) = width N + 2*N + 17 := by
  unfold width
  rw [show N+1+8 = N+8+1 by omega,Nat.succ_mul,Nat.mul_succ]
  omega

theorem widen (N : Nat) : width N ≤ width (N+1) := by
  rw [width_next]; omega

/-- A path is a list of existing subtrees, each charged at full size. -/
def Path (N : Nat) (s : Trees) : Prop :=
  s.length ≤ N ∧ ∀ p ∈ s, sizeOf p ≤ width N

def Source (N : Nat) (l : Ids) : Prop :=
  l.length ≤ N ∧ ∀ x ∈ l, x ≤ N

def Target (N : Nat) : Want → Prop
 | .omit x => x ≤ width N
 | .hit r s x => r ≤ width N ∧ Path N s ∧ x ≤ width N

def Goal (N : Nat) (t : Ticket) : Prop :=
  t.budget ≤ N ∧ t.fuel ≤ N ∧ Target N t.want

def Context (N : Nat) (e : Env) : Prop :=
  e.budget ≤ N ∧ e.fuel ≤ N ∧ sizeOf e.here ≤ width N

def Visit (N : Nat) : Mode → Prop
 | .require e => Context N e
 | .seek w => Target N w

structure Table (u : Input) (N : Nat) : Prop where
  room : u.ms.size + 3 ≤ N
  root : u.root ≤ N
  depth_le : depth u ≤ N
  source : Source N u.ids
  fields : ∀ i, (fetch u i).left ≤ N ∧ (fetch u i).right ≤ N ∧ (fetch u i).depth ≤ N

theorem Table.grow (h : Table u N) (e : N ≤ M) : Table u M :=
  ⟨Nat.le_trans h.room e,Nat.le_trans h.root e,Nat.le_trans h.depth_le e,
    ⟨Nat.le_trans h.source.1 e,fun _ m => Nat.le_trans (h.source.2 _ m) e⟩,
    fun i => ⟨Nat.le_trans (h.fields i).1 e, Nat.le_trans (h.fields i).2.1 e,
      Nat.le_trans (h.fields i).2.2 e⟩⟩

/- Each row gives bounded numerical data, including its depth. -/
section Table
variable {α : Type} [DecidableEq α]

theorem address (S : List (F α)) (a : F α) : idx S a ≤ S.length := by
  unfold idx
  induction S with
  | nil => simp
  | cons x s ih =>
    rw [List.idxOf_cons, List.length_cons]
    cases x == a <;> simp [ih]

omit [DecidableEq α] in
theorem md_le {a b : F α} (e : b ∈ a.subs) : b.md ≤ a.md := by
  induction a with
  | atom | bot => obtain rfl := List.mem_singleton.mp e; exact Nat.le_refl _
  | box a h | dia a h =>
    rcases List.mem_cons.mp e with rfl|v
    · exact Nat.le_refl _
    · exact Nat.le.step (h v)
  | conj a b i j | disj a b i j | impl a b i j =>
    rcases List.mem_cons.mp e with rfl|v
    · exact Nat.le_refl _
    · rcases List.mem_append.mp v with m|m
      · exact Nat.le_trans (i m) (Nat.le_max_left _ _)
      · exact Nat.le_trans (j m) (Nat.le_max_right _ _)

omit [DecidableEq α] in
/-- Subformulas of all depths from 0 to a.md occur in the table. -/
theorem witnesses (a : F α) (k : Nat) (h : k ≤ a.md) : ∃ b ∈ a.subs, b.md = k := by
  induction a with
  | atom | bot =>
    exact ⟨_,F.mem_subs _,Nat.le_antisymm (Nat.zero_le _) h⟩
  | box a ih | dia a ih =>
    rcases Nat.eq_or_lt_of_le h with e|v
    · exact ⟨_,F.mem_subs _,e.symm⟩
    obtain ⟨b,t,m⟩ := ih (Nat.le_of_lt_succ v)
    exact ⟨b, List.mem_cons_of_mem _ t,m⟩
  | conj a b l r | disj a b l r | impl a b l r =>
    simp only [F.md] at h
    have v : k ≤ a.md ∨ k ≤ b.md := by omega
    rcases v with g|g
    · obtain ⟨c,m,u⟩ := l g
      exact ⟨c,List.mem_cons_of_mem _ (List.mem_append.mpr (.inl m)),u⟩
    · obtain ⟨c,m,u⟩ := r g
      exact ⟨c,List.mem_cons_of_mem _ (List.mem_append.mpr (.inr m)),u⟩

theorem depth_lt (a : F α) : a.md < (Shared.stock a).length := by
  have t : List.range (a.md+1) ⊆ (Shared.stock a).map F.md := by
    intro k e
    obtain ⟨b,m,u⟩ := witnesses a k (Nat.le_of_lt_succ (List.mem_range.mp e))
    exact List.mem_map.mpr ⟨b,(Shared.mem ..).mpr m,u⟩
  simpa only [List.length_range, List.length_map] using Diagram.nodup_le List.nodup_range t

theorem row_fits (S : List (F α)) (a : F α) :
    (row S a).left ≤ S.length ∧ (row S a).right ≤ S.length := by
  cases a <;> simp only [row] <;> exact ⟨by first | apply address | exact Nat.zero_le _,
    by first | apply address | exact Nat.zero_le _⟩

theorem read (a : F α) :
    Table (input (Shared.stock a) a) ((Shared.stock a).length+3) := by
  let S := Shared.stock a
  have m : a ∈ S := (Shared.mem ..).mpr (F.mem_subs _)
  have d : a.md < S.length := depth_lt a
  constructor
  · rw [(IndexedZero.size a _).1]; exact Nat.le_refl _
  · exact Nat.le_trans (address S a) (Nat.le_add_right _ _)
  · change (fetch (input S a) (idx S a)).depth ≤ S.length+3
    rw [fetch_idx _ m,row_depth]; omega
  · refine ⟨by rw [(IndexedZero.size a _).2]; omega,?_⟩
    intro i e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
    exact Nat.le_trans (address S x) (Nat.le_add_right _ _)
  · intro i
    change (fetch (input S a) i).left ≤ S.length+3 ∧
      (fetch (input S a) i).right ≤ S.length+3 ∧ (fetch (input S a) i).depth ≤ S.length+3
    simp only [fetch,input,List.getElem?_toArray,List.getElem?_map]
    cases e : S[i]? with
    | none => simp
    | some x =>
      obtain ⟨p,q⟩ := row_fits S x
      have h := md_le (a:=a) (b:=x) ((Shared.mem ..).mp (List.mem_of_getElem? e))
      change (row S x).left ≤ S.length+3 ∧ (row S x).right ≤ S.length+3 ∧ (row S x).depth ≤ S.length+3
      rw [row_depth]
      omega
end Table

def pathBound (N : Nat) := N*(width N+1)+1


theorem listSize {β : Type} [SizeOf β] {l : List β} {m : Nat}
    (h : ∀ x ∈ l, sizeOf x ≤ m) : sizeOf l ≤ l.length * (m+1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have u := h x List.mem_cons_self
    have v := ih (fun y k => h y (List.mem_cons_of_mem _ k))
    rw [List.cons.sizeOf_spec,List.length_cons,Nat.succ_mul]
    omega

variable {l : Ids} {s : Trees} {p : Tree} {w : Want} {t : Ticket} {e : Env} {m : Mode}

theorem Source.small (a : Source N l) : sizeOf l ≤ width N := by
  have v := listSize (l:=l) (m:=N) (fun x k => by simpa using a.2 x k)
  have g := Nat.mul_le_mul_right (N+1) a.1
  unfold width
  rw [Nat.add_mul, Nat.mul_add N N 8]
  rw [Nat.mul_add N N 1] at g
  omega

theorem Source.next (a : Source N l) : Source (N+1) l :=
  ⟨Nat.le.step a.1,fun _ k => Nat.le.step (a.2 _ k)⟩

theorem Path.small (a : Path N s) : sizeOf s ≤ pathBound N :=
  Nat.le_trans (listSize a.2) (Nat.succ_le_succ (Nat.mul_le_mul_right _ a.1))

theorem Path.next (a : Path N s) : Path (N+1) s :=
  ⟨Nat.le.step a.1,fun _ k => Nat.le_trans (a.2 _ k) (widen N)⟩

theorem Path.push (a : Path N s) (h : sizeOf p ≤ width N) : Path (N+1) (p::s) := by
  refine ⟨Nat.succ_le_succ a.1,?_⟩
  intro q v
  rcases List.mem_cons.mp v with rfl|e
  · exact Nat.le_trans h (widen N)
  · exact a.next.2 q e

theorem Path.tip (a : Path N s) : sizeOf (tip s) ≤ width N := by
  cases s with
  | nil =>
    have := width_low N
    change 3 ≤ _
    omega
  | cons p s => exact a.2 p List.mem_cons_self

theorem members (p : Tree) : sizeOf p.ids ≤ sizeOf p ∧ sizeOf p.cs ≤ sizeOf p := by
  cases p; simp [Tree.ids,Tree.cs]; omega

theorem Target.next (a : Target N w) : Target (N+1) w := by
  cases w with
  | «omit» => exact Nat.le_trans a (widen N)
  | hit => exact ⟨Nat.le_trans a.1 (widen N),a.2.1.next,Nat.le_trans a.2.2 (widen N)⟩

theorem Goal.next (a : Goal N t) : Goal (N+1) t :=
  ⟨Nat.le.step a.1,Nat.le.step a.2.1,a.2.2.next⟩

theorem Context.next (a : Context N e) : Context (N+1) e :=
  ⟨Nat.le.step a.1,Nat.le.step a.2.1,Nat.le_trans a.2.2 (widen N)⟩

theorem Visit.next (a : Visit N m) : Visit (N+1) m := by
  cases m with
  | require => exact Context.next a
  | seek => exact Target.next a

theorem Target.small (a : Target N w) :
    sizeOf w ≤ 1 + 2*width N + pathBound N := by
  cases w with
  | «omit» => simp only [Target] at a; simp; omega
  | hit =>
    have := a.2.1.small
    simp only [Target] at a
    simp
    omega

theorem Goal.small (a : Goal N t) :
    sizeOf t ≤ 2 + 2*N + 2*width N + pathBound N := by
  cases t
  have := a.2.2.small
  dsimp only at this
  simp only [Goal] at a
  simp
  omega

theorem Context.small (a : Context N e) : sizeOf e ≤ 1 + 2*N + width N := by
  cases e
  simp only [Context] at a
  simp
  omega

theorem Visit.small (a : Visit N m) : sizeOf m ≤ 2 + 2*N + 2*width N + pathBound N := by
  cases m with
  | require => have := Context.small a; simp; omega
  | seek => have := Target.small a; simp; omega

def Levels (N : Nat) : Kont → Prop
 | .finish => True
 | .siblings _ c => Levels N c
 | .descend r _ _ c => r+1 ≤ N ∧ Levels N c

theorem Levels.next {c : Kont} (e : Levels N c) : Levels (N+1) c := by
  induction c with
  | finish => exact trivial
  | siblings _ _ ih => exact ih e
  | descend _ _ _ _ ih => exact ⟨Nat.le.step e.1,ih e.2⟩

/-- Resource invariant at one command. The entries in a partially
constructed tree and those still on the continuation are counted together.
The per-level slack accommodates a single newly read index. -/
def Room (N : Nat) : Cmd → Prop
 | .start => True
 | .tower d n => d ≤ N ∧ n ≤ N
 | .pow d n v => d ≤ N ∧ n ≤ N ∧ v ≤ N
 | .double d n v j | .square d n v j => d ≤ N ∧ n ≤ N ∧ v ≤ N ∧ j ≤ N
 | .enter t => Goal N t
 | .forest t c r b => Goal N t ∧ Levels N c ∧ r ≤ N ∧ sizeOf c + r + b ≤ width N
 | .yield t c v => Goal N t ∧ Levels N c ∧ sizeOf c + sizeOf v ≤ width N
 | .label t c r b n l => Goal N t ∧ Levels N c ∧ r ≤ N ∧ sizeOf c + r + b + n + sizeOf l ≤ width N
 | .pick t c r b n l v => Goal N t ∧ Levels N c ∧ r ≤ N ∧ sizeOf c + r + b + n + sizeOf l ≤ width N ∧ Source N v
 | .divide t c r i j l => Goal N t ∧ Levels N c ∧ r ≤ N ∧ sizeOf c + r + i + j + sizeOf l ≤ width N
 | .walk m r v a => Visit N m ∧ r ≤ width N ∧ sizeOf v ≤ width N ∧ Path N a
 | .here m r p a => Visit N m ∧ r ≤ width N ∧ sizeOf p ≤ width N ∧ Path N a
 | .allRows e r s l => Context N e ∧ r ≤ width N ∧ Path N s ∧ sizeOf l ≤ width N
 | .relevant e r s x | .ask e r s x => Context N e ∧ r ≤ width N ∧ Path N s ∧ x ≤ width N
 | .offer e w => Context N e ∧ Target N w
 | .matchAt w r s => Target N w ∧ r ≤ width N ∧ Path N s
 | .endAt x p | .loc x p => x ≤ width N ∧ sizeOf p ≤ width N
 | .parts _ l x y => sizeOf l ≤ width N ∧ x ≤ width N ∧ y ≤ width N
 | .children _ _ x s => x ≤ width N ∧ sizeOf s ≤ width N
 | .test _ x l => x ≤ width N ∧ sizeOf l ≤ width N
 | .sub l v => sizeOf l ≤ width N ∧ sizeOf v ≤ width N
 | .compare r p q => r ≤ width N ∧ sizeOf p ≤ width N ∧ sizeOf q ≤ width N
 | .each r s t => r ≤ width N ∧ sizeOf s ≤ width N ∧ sizeOf t ≤ width N
 | .find r p s => r ≤ width N ∧ sizeOf p ≤ width N ∧ sizeOf s ≤ width N
 | .up r s t => r ≤ width N ∧ Path N s ∧ Path N t

def limit (N : Nat) := 10 + 4*N + 5*width N + 2*pathBound N

private theorem gateSize (a : Gate) : sizeOf a = 1 := by cases a <;> simp
private theorem bitSize (a : Bool) : sizeOf a = 1 := by cases a <;> simp

theorem Room.small {c : Cmd} (h : Room N c) : sizeOf c ≤ limit N := by
  unfold limit
  cases c with
  | start | tower | pow | double | square | endAt | loc | parts | children | test | sub
    | compare | each | find =>
    simp only [Room] at h
    simp [gateSize,bitSize]; omega
  | enter =>
    have := Goal.small h
    simp; omega
  | forest | yield | label | divide =>
    simp only [Room] at h
    have := h.1.small
    simp; omega
  | pick =>
    have := h.1.small
    have := h.2.2.2.2.small
    simp only [Room] at h
    simp; omega
  | walk | here =>
    have := h.1.small
    have := h.2.2.2.small
    simp only [Room] at h
    simp; omega
  | allRows | relevant | ask =>
    have := h.1.small
    have := h.2.2.1.small
    simp only [Room] at h
    simp; omega
  | offer =>
    have := h.1.small
    have := h.2.small
    simp; omega
  | matchAt =>
    have := h.1.small
    have := h.2.2.small
    simp only [Room] at h
    simp; omega
  | up =>
    have := h.2.1.small
    have := h.2.2.small
    simp only [Room] at h
    simp; omega

theorem limit_mono (e : N ≤ M) : limit N ≤ limit M := by
  have v := Nat.add_le_add_right e 8
  have a : width N ≤ width M := Nat.mul_le_mul v v
  have b : pathBound N ≤ pathBound M := Nat.succ_le_succ (Nat.mul_le_mul e (Nat.succ_le_succ a))
  unfold limit
  omega

end IK.Indexed.Store
