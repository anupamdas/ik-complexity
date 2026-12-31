import IK.IndexedTests
import IK.IndexedRequest
import IK.IndexedGenerate
/-! Correctness of the stored-continuation search. The inequalities in
this file bound the height of the actual instruction derivation. -/
namespace IK.Indexed
open Profiles IndexedZero Diagram
variable {α : Type} [DecidableEq α] {S : List (F α)} {p : Code α} {i r b d h k : Nat}
  {l s t : Forest α} {f a : F α} {A : Fam α} {w : Want}

theorem match_run (cl : Stock S) (m : f ∈ S)
    (u : PointOK S b d i t) (v : PointOK S b d r s) :
    Checks (step (input S a)) (.matchAt (.hit i (packF S t) (idx S f)) r (packF S s))
      (testCost S.length b d+1) (i = r ∧ Up r t s ∧ result f (hd s)) := by
  by_cases z : i = r
  · subst i
    rw [eq_self, true_and]
    have z := end_ok (a:=a) cl m v.2.2 d
    refine Checks.both ?_ (up_ok u.1 v.1 (Nat.le_of_eq u.2.1) (Nat.le_of_eq v.2.1)) z
    simp [step,scan,tip_enc]
  · exact Checks.stop (a:=false) (by simp [step,scan,z]) (by simp [z])

def seekCost (n b d : Nat) := testCost n b d + 1 + walkCost b d

theorem seek_run (cl : Stock S) (root : a ∈ S) (v : Fits S a.md b l)
    (u : Purpose S b a.md w A) :
    Checks (step (input S a)) (nextWant (input S a) (packF S l) w)
      (seekCost S.length b a.md) (∃ p ∈ l, A p) := by
  cases u with
  | «omit» m => exact Checks.mono (by unfold seekCost; omega) (omit_ok m v a.md)
  | @hit f i t m pt =>
    unfold nextWant
    rw [depth_read root]
    have q := walk_exists (l:=l) (s:=[]) (r:=a.md)
      (fun r s x => match_run (a:=a) (r:=r) (s:=s) cl m pt x)
      v.sizes v.length (by trivial) rfl
    refine Checks.iff ?_ (q.mono ?_)
    · exact exists_congr fun p => and_congr Iff.rfl hit_iff
    · have := v.length; unfold seekCost walkCost; rw [Nat.succ_mul]; omega

def responds (S : List (F α)) (a : F α) (b k : Nat) (l : Forest α) : Fam α :=
  fun p => p ∈ l ∨ Alive S a.md b k p

def Searches (S : List (F α)) (a : F α) (b k h : Nat) :=
  ∀ {w A}, Purpose S b a.md w A →
    Checks (step (input S a)) (.enter ⟨b,k,w⟩) h (∃ p, Alive S a.md b k p ∧ A p)

def env (S : List (F α)) (b k : Nat) (l : Forest α) : Env := ⟨b,k,packF S l⟩

theorem offer_run (cl : Stock S) (root : a ∈ S) (v : Fits S a.md b l)
    (u : Purpose S b a.md w A) (ih : Searches S a b k h) :
    Checks (step (input S a)) (.offer (env S b k l) w)
      (h + seekCost S.length b a.md+1) (∃ p, responds S a b k l p ∧ A p) := by
  have x := seek_run cl root v u
  refine Checks.iff ?_ (Checks.either ?_ (x.mono (Nat.le_add_left _ h))
    ((ih u).mono (Nat.le_add_right h _)))
  · simp only [responds,or_and_right,exists_or]
  · rfl

theorem ask_run (cl : Stock S) (root : a ∈ S) (v : Fits S a.md b l) (m : f ∈ S)
    (u : PointOK S b a.md i s) (ih : Searches S a b k h) :
    Checks (step (input S a)) (.ask (env S b k l) i (packF S s) (idx S f))
      (h + seekCost S.length b a.md+2) (Request a.md (responds S a b k l) i s f) := by
  by_cases z : Active f
  · have x := test_ok (a:=a) m u.2.2 a.md
    have y := offer_run cl root v (.hit m u) ih
    refine Checks.iff (request z) (Checks.either ?_ (x.mono ?_) y)
    · simp only [step,scan,fetch_idx _ m,tip_enc]
      cases f <;> first | contradiction | rfl
    · unfold seekCost; omega
  · refine Checks.stop (a:=true) ?_ ?_
    · simp only [step,scan,fetch_idx _ m]
      cases f <;> first | rfl | exact (z trivial).elim
    · cases f <;> first | exact (z trivial).elim | exact iff_of_true rfl trivial

def Here (S : List (F α)) (a : F α) (b k : Nat) (l : Forest α) (i : Nat)
    (s : Forest α) (f : F α) :=
  f.md ≤ i → Local (hd s) f ∧ Request a.md (responds S a b k l) i s f

theorem relevant_run (cl : Stock S) (root : a ∈ S) (v : Fits S a.md b l) (m : f ∈ S)
    (u : PointOK S b a.md i s) (ih : Searches S a b k h) :
    Checks (step (input S a)) (.relevant (env S b k l) i (packF S s) (idx S f))
      (h + seekCost S.length b a.md+3) (Here S a b k l i s f) := by
  by_cases z : f.md ≤ i
  · unfold Here
    simp only [z, forall_const]
    have x := local_ok (a:=a) cl m u.2.2 a.md
    refine Checks.both ?_ (x.mono ?_) (ask_run cl root v m u ih)
    · simp [step,scan,fetch_idx _ m,row_depth,z]
    · unfold seekCost; omega
  · exact Checks.stop (a:=true) (by simp [step,scan,fetch_idx _ m,row_depth,z])
      (iff_of_true rfl (fun g => (z g).elim))

theorem rows_run (cl : Stock S) (root : a ∈ S) (v : Fits S a.md b l)
    (u : PointOK S b a.md i s) (ih : Searches S a b k h) {R : List (F α)} (sub : R ⊆ S) :
    Checks (step (input S a)) (.allRows (env S b k l) i (packF S s) (R.map (idx S)))
      (h + seekCost S.length b a.md+4+R.length) (∀ f ∈ R, Here S a b k l i s f) := by
  induction R with
  | nil => exact Checks.stop (a:=true) rfl (by simp)
  | cons f R tail =>
    rw [List.forall_mem_cons,List.length_cons,← Nat.add_assoc]
    have x := relevant_run cl root v (sub List.mem_cons_self) u ih
    exact Checks.both rfl (x.mono (by omega)) (tail (fun _ m => sub (List.mem_cons_of_mem _ m)))

def verifyCost (n b d : Nat) := seekCost n b d + 4 + n + walkCost b d

theorem verify_run (cl : Stock S) (root : a ∈ S) (v : Fits S a.md b l)
    (ih : Searches S a b k h) :
    Checks (step (input S a)) (.walk (.require (env S b k l)) a.md (packF S l) [])
      (h + verifyCost S.length b a.md)
      (∀ p ∈ l, passes S a.md (responds S a b k l) p) := by
  have t := walk_forall (e:=env S b k l) (l:=l) (s:=[]) (r:=a.md) (d:=a.md)
    (fun i s u => rows_run (i:=i) (s:=s) cl root v u ih (List.Subset.refl S))
    v.sizes v.length (by trivial) rfl
  refine Checks.iff ?_ (t.mono ?_)
  · constructor
    · intro g p m i s o
      exact g p m (i,s) (Resource.visit_complete o)
    · intro g p m z x
      exact g p m _ _ (Resource.visit_iff.mp x)
  · have := v.length; unfold verifyCost walkCost; rw [Nat.succ_mul]; omega

theorem yield_run (cl : Stock S) (root : a ∈ S) (u : Purpose S b a.md w A)
    (ih : Searches S a b k h) (l : Forest α) (v : Fits S a.md b l) :
    Checks (step (input S a)) (.yield ⟨b,k,w⟩ .finish (packF S l))
      (h + verifyCost S.length b a.md+1)
      ((∃ p ∈ l, A p) ∧ ∀ p ∈ l, passes S a.md (responds S a b k l) p) := by
  have q := seek_run cl root v u
  refine Checks.both ?_ (q.mono ?_) (verify_run cl root v ih)
  · simp [step,build,env,depth_read root]
  · unfold verifyCost; omega

def layerCost (n b d : Nat) := verifyCost n b d + genCost n b + 2

theorem search_run (cl : Stock S) (root : a ∈ S) (b k : Nat) :
    Searches S a b k (1 + k*layerCost S.length b a.md) := by
  induction k with
  | zero =>
    intro w A _
    rw [Nat.zero_mul]
    exact Checks.stop (a:=false) rfl (by simp [Alive])
  | succ k ih =>
    intro w A h
    have q := generate (yield_run cl root h ih)
    rw [Nat.succ_mul]
    refine Checks.iff ?_ (Checks.mono ?_ (Checks.go ?_ q))
    · constructor
      · rintro ⟨l,v,⟨p,m,u⟩,g⟩; exact ⟨p,⟨l,v,m,g⟩,u⟩
      · rintro ⟨p,⟨l,v,m,g⟩,u⟩; exact ⟨l,v,⟨p,m,u⟩,g⟩
    · unfold layerCost; omega
    · simp [step,build,depth_read root]

end IK.Indexed
