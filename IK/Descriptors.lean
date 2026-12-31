import IK.Terminal
/-! Count types by the number of strict increases still possible
in the projected theory (Corollary A.2). -/
namespace IK.Types
open F Polarity Classical Profiles IPC Diagram
variable {α : Type} {S H : List (F α)} {p c : F α}
  {M N : Model (F α)} {x z : M.W} {y : N.W}
  {P : Pitts (F α)} {k i : Nat} {b : Bool}

inductive Desc (α : Type) where
  | node (l : List (F α)) (t : Theory α) (cs : List (Desc α))

def count (q : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => q * q * 2^(count q i)

structure Plan (α : Type) where
  stock : List (F α)
  names : List (F α)
  sign : Bool
  pool : List (Theory α)
variable (A : Plan α)
def records : Nat → List (Desc α)
 | 0 => []
 | i+1 => cross (fun l z => Desc.node l z.1 z.2)
            (subsets A.names) (cross Prod.mk A.pool (subsets (records i)))

theorem univ_length (h : A.pool.length = 2^A.names.length) (i) :
    (records A i).length = count (2^A.names.length) i := by
  induction i <;> simp [records,count,cross_length,subset_length,h, *,Nat.mul_assoc]

def partA (M : Model (F α)) (x : M.W) := part A.stock A.sign M x

def Next (M : Model (F α)) (x z : M.W) :=
  M.le x z ∧ partA A M x ≠ partA A M z

def Room (M : Model (F α)) (x : M.W) (i : Nat) :=
  ∃ l : List (Theory α), l.length ≤ i ∧
    ∀ z, M.le x z → partA A M z ∈ l ∧ partA A M z ∈ A.pool

variable {A}
theorem in_room (u : Room A M x i) : partA A M x ∈ A.pool := by
  obtain ⟨_,_,h⟩ := u
  exact (h x (M.refl _)).2

theorem no_room (u : Room A M x 0) : False := by
  obtain ⟨l,h,g⟩ := u
  have t := List.length_pos_of_mem (g _ (M.refl _)).1
  omega

theorem step_room (u : Room A M x (i+1)) (h : Next A M x z) : Room A M z i := by
  obtain ⟨l,j,g⟩ := u
  refine ⟨l.erase (partA A M x),?_,?_⟩
  · rw [List.length_erase_of_mem (g _ (M.refl _)).1]
    omega
  · intro w e
    have r := g w (M.trans h.1 e)
    have ne : partA A M w ≠ partA A M x := by
      intro q
      apply h.2
      funext a
      apply propext
      constructor
      · exact fun f => ⟨f.1,M.persist _ h.1 f.2⟩
      · rw [← q]
        exact fun f => ⟨f.1,M.persist _ e f.2⟩
    exact ⟨(List.mem_erase_of_ne ne).mpr r.1,r.2⟩

variable (A)
noncomputable def describe (M : Model (F α)) : Nat → M.W → Desc α
 | 0,x => .node (vector A.names M x) (partA A M x) []
 | i+1,x => .node (vector A.names M x) (partA A M x)
    (bits (records A i) (fun d => ∃ z, Next A M x z ∧ describe M i z = d))

variable {A}
theorem inside (h : Room A M x i) : describe A M i x ∈ records A i := by
  cases i with
  | zero => exact False.elim (no_room h)
  | succ i =>
    exact cross_mem _ (subset_mem _ _) (cross_mem _ (in_room h) (subset_mem _ _))

theorem descend (h : Room A M x (i+1))
    (e : describe A M (i+1) x = describe A N (i+1) y) (t : Next A M x z) :
    ∃ w, Next A N y w ∧ describe A M i z = describe A N i w := by
  simp only [describe,Desc.node.injEq] at e
  have g : describe A M i z ∈ bits (records A i) (fun d => ∃ z, Next A M x z ∧ describe A M i z = d) :=
    mem_bits.mpr ⟨inside (step_room h t),z,t,rfl⟩
  rw [e.2.2] at g
  obtain ⟨w,p,q⟩ := (mem_bits.mp g).2
  exact ⟨w,p,q.symm⟩

def Rise (A : Plan α) (M N : Model (F α)) (x : M.W) (y : N.W) :=
  ∀ z, Next A M x z → ∃ w, N.le y w ∧ Agree A.stock M N z w

theorem part_at {a} (e : partA A M x = partA A N y) (s : Signed A.stock A.sign a) :
    M.sat a x ↔ N.sat a y := by
  have q : part A.stock A.sign M x a = part A.stock A.sign N y a := congrFun e a
  simpa only [part,s,true_and] using Iff.of_eq q

theorem arrow_step {a d : F (F α)} {s} (g : Rise A M N x y)
    (sa : Signed A.stock A.sign a) (sd : Signed A.stock s d)
    (ia : M.sat a x ↔ N.sat a y) (id' : M.sat d x ↔ N.sat d y)
    (h : N.sat (impl a d) y) : M.sat (impl a d) x := by
  intro z l e
  by_cases q : M.sat a x
  · exact M.persist _ l (id'.mpr (h y (N.refl _) (ia.mp q)))
  · have ne := fun eq => q ((part_at (A:=A) (M:=M) (N:=M) (x:=x) (y:=z) eq sa).mpr e)
    obtain ⟨w,k,v⟩ := g z ⟨l,ne⟩
    exact (v sd).mpr (h w k ((v sa).mp e))

theorem describe_agree (heads : Heads A.stock A.names) (hx : Room A M x i)
    (hy : Room A N y i) (h : describe A M i x = describe A N i y) : Agree A.stock M N x y := by
  induction i generalizing x y with
  | zero => exact False.elim (no_room hx)
  | succ i ih =>
    have f : Rise A M N x y := by
      intro z v
      obtain ⟨w,u,g⟩ := descend hx h v
      exact ⟨w,u.1,ih (step_room hx v) (step_room hy u) g⟩
    have g : Rise A N M y x := by
      intro w u
      obtain ⟨z,v,q⟩ := descend hy h.symm u
      exact ⟨z,v.1,fun s => (ih (step_room hx v) (step_room hy u) q.symm s).symm⟩
    simp only [describe,Desc.node.injEq] at h
    intro a b s
    induction s with
    | tt => exact ⟨fun _ => N.always,fun _ => M.always⟩
    | ff => exact Iff.rfl
    | bx m | dm m => exact vector_same h.1 _ (heads _ m trivial)
    | both _ _ a d => exact and_congr a d
    | either _ _ a d => exact or_congr a d
    | @arrow t a d sa sd u v =>
      by_cases z : t = A.sign
      · subst t
        exact part_at h.2.1 (.arrow sa sd)
      · have eq : (!t) = A.sign := by cases t <;> cases k : A.sign <;> simp_all
        rw [eq] at sa
        exact ⟨arrow_step g sa sd u.symm v.symm,arrow_step f sa sd u v⟩

theorem catalogue_one (heads : Heads S H) (g : Terminal P S k c b) :
    ∃ l : List (Theory α), l.length = count (2^H.length) (2^H.length) ∧
      ∀ (M : Model (F α)) x, At P S k M x → M.V c x → typeOf S M x ∈ l := by
  obtain ⟨l,size,cov⟩ := pooling heads g
  let A : Plan α := ⟨S,H,b,l⟩
  let q := 2^H.length
  let R (d : Desc α) (t : Theory α) :=
    ∃ M : Model (F α), ∃ x, Room A M x q ∧ describe A M q x = d ∧ t = typeOf S M x
  have pick : ∀ d, ∃ t, (∃ u, R d u) → R d t := by
    intro d
    by_cases v : ∃ t, R d t
    · exact ⟨v.choose,fun _ => v.choose_spec⟩
    · exact ⟨fun _ => False,fun e => False.elim (v e)⟩
  obtain ⟨f,t⟩ := Classical.skolem.mp pick
  refine ⟨(records A q).map f,by rw [List.length_map]; exact univ_length A size q,?_⟩
  intro M x a m
  have h : Room A M x q := by
    refine ⟨l,Nat.le_of_eq size,?_⟩
    intro z e
    have j := cov M z ⟨a.1,M.persist _ e a.2⟩ (M.mono e m)
    exact ⟨j,j⟩
  obtain ⟨N,y,v,j,e⟩ := t (describe A M q x) ⟨_,M,x,h,rfl,rfl⟩
  refine List.mem_map.mpr ⟨_,inside h,e.trans ?_⟩
  have h' : Agree S N M y x := describe_agree (A:=A) heads v h j
  funext u
  apply propext
  constructor
  · rintro ⟨⟨s,w⟩,a⟩
    exact ⟨⟨s,w⟩,(h' w).mp a⟩
  · rintro ⟨⟨s,w⟩,a⟩
    exact ⟨⟨s,w⟩,(h' w).mpr a⟩

def terminalCharge (m : Nat) (c : F α) :=
  let n := count (2^m) (2^m)
  if pos c then 2^(m-1+n) else n

theorem terminal_bound (L : Lyndon S) (heads : Heads S H)
    (test : ∀ c ∈ H, ∃ b, Terminal P S k c b) :
    ∃ r, k ≤ r ∧ r ≤ k + (H.map (terminalCharge H.length)).sum ∧ Stable P S r := by
  have pick : ∀ c, ∃ l : List (Theory α), c ∈ H →
      l.length = count (2^H.length) (2^H.length) ∧
      ∀ (M : Model (F α)) x, At P S k M x → M.V c x → typeOf S M x ∈ l := by
    intro c
    by_cases h : c ∈ H
    · obtain ⟨b,t⟩ := test c h
      obtain ⟨l,g⟩ := catalogue_one heads t
      exact ⟨l,fun _ => g⟩
    · exact ⟨[],fun m => False.elim (h m)⟩
  obtain ⟨C,h⟩ := Classical.skolem.mp pick
  have cat : Catalogue P S H k C := fun c m => (h c m).2
  have eq : H.map (contribution H.length C) = H.map (terminalCharge H.length) := by
    apply List.map_congr_left
    intro c m
    unfold contribution terminalCharge
    rw [(h c m).1]
  rw [← eq]
  exact signed_bound L heads cat
end IK.Types
