import IK.ProofRestriction
/-! Local permanence and the three-box estimate. -/
namespace IK.Lifting
open F IPC Types Round
variable {α : Type} {K : Frame} {x : K.W} {S H : List (F α)}
  {A : Tuple K α} {P : Pitts (F α)} {s t l D r : Nat} {a b c p : F α}

theorem Local.permanent (bx : Boxes S) (m : box a ∈ S) (h : Local P S (box a) r)
    (s : Nat) (u : A.v (box a) x) (t : Stage P S r A x) : Stage P S s A x := by
  induction s generalizing K with
  | zero => exact A.model.always
  | succ s ih =>
    refine ⟨ih u t,(meet_sat ..).mpr ?_⟩
    intro w q
    obtain ⟨c,m',rfl⟩ := List.mem_map.mp q
    cases c with
    | box b =>
      intro y l v
      have j : Stage P S (r+1) A y := h A.model y (A.mono l u) (t.more l)
      refine j.bx (Nat.lt_succ_self _) m' ?_
      apply Classical.byContradiction
      intro no
      obtain ⟨L,p,z,B,k,e,g,n⟩ := needU no
      exact n (e.use (ih (e.order.bx m (A.mono (K.trans l k) u)) g)
        ((A.lift p _ udepth z).mpr (A.model.persist _ k v)))
    | dia c => exact (bx c m').elim
    | _ => exact A.model.always

def boxChoice : List (F α) → F (F α)
  | [] => bot
  | box a :: t => disj (atom (box a)) (boxChoice t)
  | _ :: t => boxChoice t

theorem boxChoice_md (S : List (F α)) : (boxChoice S).md = 0 := by
  induction S with
  | nil => rfl
  | cons a t ih => cases a <;> simp [boxChoice,md,ih]

def boxGuard (S : List (F α)) : Pure (F α) := ⟨boxChoice S,boxChoice_md _⟩

theorem boxChoice_at : A.atF (boxGuard S).val x ↔ ∃ a, box a ∈ S ∧ A.v (box a) x := by
  change A.atF (boxChoice S) x ↔ _
  induction S with
  | nil => simp [boxChoice,Val.atF,Model.sat]
  | cons a t ih =>
    cases a with
    | box a =>
      change (A.v (box a) x ∨ A.atF (boxChoice t) x) ↔ _
      simp [ih,or_and_right,exists_or]
    | _ => simpa [boxChoice] using ih

theorem box_depends : Depends (boxGuard S) := by
  intro K A u x t
  obtain ⟨a,m,v⟩ := boxChoice_at.mp t
  exact boxChoice_at.mpr ⟨a,m,v⟩

theorem box_transfers (cl : Stock.Closed S) (bx : Boxes S) : Transfers S (boxGuard S) := by
  intro K A B C x u h t e
  apply edge
  · intro y l a m v
    have j := (e.more l).bx m v
    have k := t y l (boxChoice_at.mpr ⟨a,m,j.2⟩)
    exact ⟨(equal_matrix (fun _ z => u _ (K.trans l z)) (h.more l) k (cl.boxes m)).mp j.1,
      (h.more l).bx m j.2⟩
  · intro _ _ a m
    exact (bx a m).elim

theorem box_under (bx : Boxes S) (h : Three S b c p) (s : Nat) :
    Under P S 20 s (anyGuard α) (boxGuard S) := by
  intro K A x e _ t
  obtain ⟨a,m,v⟩ := boxChoice_at.mp t
  have g : ∃ c p, Three S (box a) c p := by
    rcases h _ m trivial with rfl|rfl|rfl
    · exact ⟨_,_,h⟩
    · refine ⟨b,p,?_⟩
      intro z i j
      rcases h z i j with y|y|y
      · exact .inr (.inl y)
      · exact .inl y
      · exact .inr (.inr y)
    · refine ⟨b,c,?_⟩
      intro z i j
      rcases h z i j with y|y|y
      · exact .inr (.inl y)
      · exact .inr (.inr y)
      · exact .inl y
  obtain ⟨d,f,q⟩ := g
  obtain ⟨r,l,z⟩ := local_early P bx q
  exact z.permanent bx m s v (e.old l)

theorem groups_md (bound : ∀ a ∈ S, Modal a → a.md ≤ D) :
    ∀ a ∈ S, Modal a → 0 < a.md ∧ a.md ≤ D := by
  intro a m g
  refine ⟨?_,bound a m g⟩
  cases a <;> first | exact Nat.zero_lt_succ _ | contradiction

theorem three_boxes (P : Pitts (F α)) (cl : Stock.Closed S) (bx : Boxes S) (h : Three S b c p)
    (hd : 0 < D) (bound : ∀ a ∈ S, Modal a → a.md ≤ D) : Stable P S (20+D) :=
  direct (matrix_lift cl box_depends (box_transfers cl bx)) hd (groups_md bound)
    (Nat.zero_le _) (box_under bx h _)

theorem monotone_bound (P : Pitts (F α)) (cl : Stock.Closed S) (hd : 0 < D)
    (bound : ∀ a ∈ S, Modal a → a.md ≤ D)
    (bx : ∀ a, box a ∈ S → Inc S a) (dm : ∀ a, dia a ∈ S → Dec S a) :
    Stable P S D := by
  have t : Depends (noneGuard α) := fun _ _ _ e => e
  simpa using no_condition (P:=P) (matrix_lift cl t (monotone_transfers bx dm)) hd (groups_md bound)

theorem stable_bound (P : Pitts (F α)) (cl : Stock.Closed S) (hd : 0 < D)
    (bound : ∀ a ∈ S, Modal a → a.md ≤ D)
    (hh : Heads S H) (hs : ∀ a ∈ H, a ∈ S ∧ Modal a)
    (bx : ∀ a, box a ∈ S → Inc S a ∨ DoubleNeg a)
    (dm : ∀ a, dia a ∈ S → Dec S a ∨ DoubleNeg a) : Stable P S (H.length*D) := by
  simpa using plateau (P:=P) (matrix_lift cl choice_depends (stable_transfers cl bx dm))
    hd (groups_md bound) hh hs

end IK.Lifting
