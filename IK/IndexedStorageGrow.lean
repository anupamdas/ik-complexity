import IK.IndexedStorageData

/-!
Preservation of the space invariant by inspection of the instruction
table. Both successors of a fork must meet it. These proofs do not use
the denotation of any command, only its fields and transition.
-/
namespace IK.Indexed.Store
open IndexedZero

variable {N : Nat} {u : Input} {c : Cmd}

def Children (N : Nat) : Op Cmd → Prop
 | .stop _ => True
 | .go x | .flip x => Room N x
 | .fork _ x y => Room N x ∧ Room N y

theorem Children.child {o : Op Cmd} (h : Children N o) (z : Cmd) (g : Child o z) : Room N z := by
  cases o with
  | stop => contradiction
  | go | flip => cases g; exact h
  | fork => rcases g with rfl|rfl; exact h.1; exact h.2

theorem next_bound (q : Table u N) {s : Trees} {w : Want}
    (l : sizeOf s ≤ width N) (h : Target N w) : Room (N+1) (nextWant u s w) := by
  have a := width_low N
  cases w with
  | «omit» => exact ⟨Target.next h,Nat.le_trans l (widen N)⟩
  | hit =>
    exact ⟨Target.next h,Nat.le_trans q.depth_le (Nat.le_trans (by omega) (widen N)),
      Nat.le_trans l (widen N), by simp [Path]⟩

theorem prep_ok (q : Table u N) (e : Room N c) : Children (N+1) (prep u c) := by
  have := q.depth_le
  have := q.room
  have := q.root
  have := width_low (N+1)
  cases c with
  | start => simp only [prep,Children,Room]; omega
  | tower d n =>
    cases d <;> simp only [Room,prep,Children] at * <;> omega
  | pow d n v =>
    cases n <;> simp only [Room,prep,Children] at * <;> omega
  | double d n v j =>
    cases j <;> simp only [Room,prep,Children] at * <;> omega
  | square n i j v =>
    cases j <;> cases i <;> simp only [Room,prep,Children,Goal,Target, Nat.zero_eq] at * <;> omega
  | _ => exact trivial

theorem build_ok (q : Table u N) (e : Room N c) : Children (N+1) (build u c) := by
  have low := width_low N
  have wide := width_next N
  have room := q.room
  have dep := q.depth_le
  cases c with
  | enter t =>
    rcases t with ⟨b,_|k,w⟩
    · exact trivial
    · simp only [Room,Goal] at e
      exact ⟨⟨by dsimp only; omega,by dsimp only; omega,e.2.2.next⟩,trivial,by omega,by simp; omega⟩
  | forest t c r b =>
    obtain ⟨a,y,d,g⟩ := e
    cases b with
    | zero => exact ⟨a.next,y.next,by simp; omega⟩
    | succ b =>
      exact ⟨⟨a.next,y.next,by simp; omega⟩,⟨a.next,y.next,by omega,by simp; omega⟩⟩
  | yield t c v =>
    obtain ⟨a,y,g⟩ := e
    cases c with
    | finish =>
      have k : sizeOf v ≤ width N := by omega
      exact ⟨next_bound q k a.2.2,⟨⟨Nat.le.step a.1,Nat.le.step a.2.1,by dsimp only; omega⟩,
        by omega,by omega, by simp [Path]⟩⟩
    | siblings =>
      simp at g
      exact ⟨a.next,Levels.next y,by simp; omega⟩
    | descend =>
      simp at g
      exact ⟨a.next,y.2.next,Nat.le.step y.1,by simp; omega⟩
  | label t c r b n l =>
    obtain ⟨a,y,d,g⟩ := e
    cases n with
    | zero => exact ⟨a.next,y.next,by omega,by omega⟩
    | succ n => exact ⟨⟨a.next,y.next,by omega,by omega⟩,⟨a.next,y.next,by omega,by omega,q.source.next⟩⟩
  | pick t c r b n l src =>
    obtain ⟨a,y,d,g,f⟩ := e
    cases src with
    | nil => exact trivial
    | cons x s =>
      have h := f.2 x List.mem_cons_self
      have m := f.1
      rw [List.length_cons] at m
      exact ⟨⟨a.next,y.next,by omega,by simp; omega⟩,
        ⟨a.next,y.next,by omega,by omega,⟨by omega,fun _ k => f.next.2 _ (List.mem_cons_of_mem _ k)⟩⟩⟩
  | divide t c r i j l =>
    obtain ⟨a,y,d,g⟩ := e
    cases r with
    | zero => exact ⟨a.next,y.next,Nat.zero_le _,by simp; omega⟩
    | succ r =>
      cases j with
      | zero => exact ⟨a.next,⟨by omega,y.next⟩,by omega,by simp; omega⟩
      | succ j => exact ⟨⟨a.next,⟨by omega,y.next⟩,by omega,by simp; omega⟩,
          ⟨a.next,y.next,by omega,by omega⟩⟩
  | _ => exact trivial

theorem scan_ok (q : Table u N) (e : Room N c) : Children (N+1) (scan u c) := by
  have wide := width_next N
  have l := q.source.small
  cases c with
  | walk m r v s =>
    obtain ⟨a,b,t,y⟩ := e
    cases v with
    | nil => exact trivial
    | cons p v =>
      rw [List.cons.sizeOf_spec] at t
      exact ⟨⟨a.next,by omega,by omega,y.next⟩,⟨a.next,by omega,by omega,y.next⟩⟩
  | here m r p s =>
    obtain ⟨a,b,t,y⟩ := e
    have ids := y.push t
    have kids := (members p).2
    cases m <;> cases r
    · exact ⟨a.next,by omega,ids,by omega⟩
    · exact ⟨⟨a.next,by omega,ids,by omega⟩,⟨a.next,by omega,by omega,ids⟩⟩
    · exact ⟨a.next,by omega,ids⟩
    · exact ⟨⟨a.next,by omega,ids⟩,⟨a.next,by omega,by omega,ids⟩⟩
  | allRows f r s v =>
    obtain ⟨a,b,t,y⟩ := e
    cases v with
    | nil => exact trivial
    | cons x v =>
      simp at y
      exact ⟨⟨a.next,by omega,t.next,by omega⟩,⟨a.next,by omega,t.next,by omega⟩⟩
  | relevant f r s x =>
    obtain ⟨a,b,t,y⟩ := e
    have := t.tip
    rw [scan]; split
    · exact ⟨⟨by omega,by omega⟩,⟨a.next,by omega,t.next,by omega⟩⟩
    · exact trivial
  | ask f r s x =>
    obtain ⟨a,b,t,y⟩ := e
    have := Nat.le_trans (members (tip s)).1 t.tip
    rw [scan]; split
    · exact ⟨⟨by omega,by omega⟩,⟨a.next,⟨by omega,t.next,by omega⟩⟩⟩
    · exact ⟨⟨by omega,by omega⟩,⟨a.next,⟨by omega,t.next,by omega⟩⟩⟩
    · exact trivial
  | offer f w =>
    obtain ⟨a,b⟩ := e
    exact ⟨next_bound q a.2.2 b, a.next.1,a.next.2.1,b.next⟩
  | matchAt w r s =>
    obtain ⟨a,b,t⟩ := e
    have := t.tip
    cases w with
    | «omit» => exact trivial
    | hit i k x =>
      obtain ⟨j,v,p⟩ := a
      rw [scan]; split
      · exact ⟨⟨by omega,v.next,t.next⟩,⟨by omega,by omega⟩⟩
      · exact trivial
  | _ => exact trivial

theorem local_ok (q : Table u N) (e : Room N c) : Children (N+1) (localStep u c) := by
  have wide := width_next N
  have low := width_low N
  cases c with
  | endAt x p | loc x p =>
    obtain ⟨hl,hr,_⟩ := q.fields x
    obtain ⟨a,b⟩ := members p
    obtain ⟨v,t⟩ := e
    simp only [localStep]
    split <;> simp only [Children,Room] <;> omega
  | parts g l x y =>
    obtain ⟨a,b,d⟩ := e
    cases g <;> simp only [localStep,Children,Room] <;> omega
  | children a b x l =>
    obtain ⟨v,t⟩ := e
    cases l with
    | nil => exact trivial
    | cons p l =>
      have := (members p).1
      rw [List.cons.sizeOf_spec] at t
      exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  | test b x l =>
    obtain ⟨v,t⟩ := e
    cases l with
    | nil => exact trivial
    | cons y l =>
      rw [List.cons.sizeOf_spec] at t
      rw [localStep]; split
      · exact trivial
      · exact ⟨by omega,by omega⟩
  | _ => exact trivial

theorem maps_ok (e : Room N c) : Children (N+1) (maps c) := by
  have wide := width_next N
  cases c with
  | sub l v =>
    obtain ⟨a,b⟩ := e
    cases l with
    | nil => exact trivial
    | cons x l =>
      simp at a
      exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  | compare r p q =>
    obtain ⟨a,b,v⟩ := e
    have := members p
    have := members q
    cases r with
    | zero => exact ⟨by omega,by omega⟩
    | succ r => exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega,by omega⟩⟩
  | each r s t =>
    obtain ⟨a,b,v⟩ := e
    cases s with
    | nil => exact trivial
    | cons p l =>
      rw [List.cons.sizeOf_spec] at b
      exact ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩⟩
  | find r p s =>
    obtain ⟨a,b,v⟩ := e
    cases s with
    | nil => exact trivial
    | cons q l =>
      rw [List.cons.sizeOf_spec] at v
      exact ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩⟩
  | up r s t =>
    obtain ⟨a,b,v⟩ := e
    cases s with
    | nil => cases t <;> exact trivial
    | cons p s =>
      cases t with
      | nil => exact trivial
      | cons q t =>
        have tail {x : Tree} {l : Trees} (k : Path N (x::l)) : Path (N+1) l := by
          have j := k.1
          rw [List.length_cons] at j
          exact ⟨by omega,fun _ n => k.next.2 _ (List.mem_cons_of_mem _ n)⟩
        exact ⟨⟨by omega,b.next.2 p List.mem_cons_self,v.next.2 q List.mem_cons_self⟩,
          ⟨by omega,tail b,tail v⟩⟩
  | _ => exact trivial

theorem preserve (q : Table u N) (e : Room N c) : Children (N+1) (step u c) := by
  cases c with
  | start | tower | pow | double | square => exact prep_ok q e
  | enter | forest | yield | label | pick | divide => exact build_ok q e
  | walk | here | allRows | relevant | ask | offer | matchAt => exact scan_ok q e
  | loc | parts | children | test | endAt => exact local_ok q e
  | _ => exact maps_ok e

end IK.Indexed.Store
