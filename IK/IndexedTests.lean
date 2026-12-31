import IK.IndexedTestsLocal

/-! Child comparison, root domination and simultaneous comparison
along two paths. Sibling scans increase the height additively. -/
namespace IK.Indexed
open Profiles Diagram IndexedZero
variable {α : Type} [DecidableEq α] {S : List (F α)} {a : F α} {b r d : Nat}
  {l s : Forest α} {p q : Code α} {h : Nat}

theorem sub_scan {L : List (F α)} (u : L ⊆ S) (v : Sized S r b q) :
    Checks (step (input S a)) (.sub (L.map (idx S)) (enc S q).ids)
      (S.length+1+L.length) (L ⊆ lab q) := by
  induction L with
  | nil =>
    rw [List.length_nil,Nat.add_zero]
    exact Checks.stop (a:=true) rfl (by simp)
  | cons g L ih =>
    have t := Checks.mono (Nat.le_add_right (S.length+1) L.length)
      (read_id (a:=a) true (u List.mem_cons_self) v)
    have recStep := ih (fun _ z => u (List.mem_cons_of_mem _ z))
    rw [List.length_cons,← Nat.add_assoc]
    exact Checks.iff (by simp [sign,List.cons_subset]) (Checks.both rfl t recStep)

theorem sub_ok (u : Sized S r b p) (v : Sized S r b q) :
    Checks (step (input S a)) (.sub (enc S p).ids (enc S q).ids)
      (2*S.length+1) (lab p ⊆ lab q) := by
  rw [enc_ids]
  exact Checks.mono (by have := u.fields.2.1; omega) (sub_scan u.fields.1 v)

theorem find_scan (u : Sized S r b p) (m : ∀ q ∈ l, Sized S r b q)
    (ih : ∀ {p q}, Sized S r b p → Sized S r b q →
      Checks (step (input S a)) (.compare r (enc S p) (enc S q)) h (Dom r p q)) :
    Checks (step (input S a)) (.find r (enc S p) (packF S l))
      (h+1+l.length) (∃ q ∈ l, Dom r p q) := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.add_zero]
    exact Checks.stop (a:=false) rfl (by simp)
  | cons q l tail =>
    obtain ⟨v,f⟩ := List.forall_mem_cons.mp m
    rw [List.length_cons,← Nat.add_assoc]
    have w := Checks.mono (show h ≤ h+1+l.length by omega) (ih u v)
    exact Checks.iff (by simp) (Checks.either rfl w (tail f))

theorem each_scan (v : ∀ p ∈ s, Sized S r b p) (m : Fits S r b l)
    (ih : ∀ {p q}, Sized S r b p → Sized S r b q →
      Checks (step (input S a)) (.compare r (enc S p) (enc S q)) h (Dom r p q)) :
    Checks (step (input S a)) (.each r (packF S s) (packF S l))
      (h+1+b+1+s.length) (∀ p ∈ s, ∃ q ∈ l, Dom r p q) := by
  induction s with
  | nil =>
    rw [List.length_nil,Nat.add_zero]
    exact Checks.stop (a:=true) rfl (by simp)
  | cons p s tail =>
    obtain ⟨u,f⟩ := List.forall_mem_cons.mp v
    rw [List.length_cons,← Nat.add_assoc]
    have w := Checks.mono (show h+1+l.length ≤ h+1+b+1+s.length by have := m.length; omega)
      (find_scan u m.sizes ih)
    exact Checks.iff (by simp) (Checks.both rfl w (tail f))

def cmpCost (n b r : Nat) := r*(2*b+3)+2*n+3

theorem cmp_ok (v : Sized S r b p) (w : Sized S r b q) :
    Checks (step (input S a)) (.compare r (enc S p) (enc S q))
      (cmpCost S.length b r) (Dom r p q) := by
  induction r generalizing p q with
  | zero =>
    apply Checks.mono (show 2*S.length+1+1 ≤ cmpCost S.length b 0 by unfold cmpCost; omega)
    exact Checks.go rfl (sub_ok v w)
  | succ r ih =>
    have u : Fits S r b (kids p) := v.fields.2.2
    have t : Fits S r b (kids q) := w.fields.2.2
    have left := sub_ok (a:=a) v w
    have right := each_scan u.sizes t ih
    rw [Dom]
    apply Checks.mono (show cmpCost S.length b r+1+b+1+b+1 ≤ cmpCost S.length b (r+1) by
      unfold cmpCost; rw [Nat.succ_mul r]; omega)
    exact Checks.both (by simp [step,maps])
      (Checks.mono (by unfold cmpCost; omega) left)
      (Checks.mono (by have := u.length; omega) right)

theorem up_scan (v : Trail S b r s) (w : Trail S b r l) (e : r+s.length ≤ d+1) :
    Checks (step (input S a)) (.up r (packF S s) (packF S l))
      (cmpCost S.length b d+1+s.length) (Up r s l) := by
  induction s generalizing l r with
  | nil =>
    rw [List.length_nil,Nat.add_zero]
    cases l with
    | nil => exact Checks.stop (a:=true) rfl (by simp [Up])
    | cons => exact Checks.stop (a:=false) rfl (by simp [Up])
  | cons p s ih =>
    rw [List.length_cons,← Nat.add_assoc]
    cases l with
    | nil => exact Checks.stop (a:=false) rfl (by simp [Up])
    | cons q l =>
      have k := cmp_ok (a:=a) v.1 w.1
      rw [List.length_cons] at e
      have j := Nat.mul_le_mul_right (2*b+3) (show r ≤ d by omega)
      exact Checks.both rfl (Checks.mono (by unfold cmpCost; omega) k)
        (ih v.2 w.2 (by omega))

theorem up_ok (v : Trail S b r s) (w : Trail S b r l)
    (e : r+s.length ≤ d+1) (_g : r+l.length ≤ d+1) :
    Checks (step (input S a)) (.up r (packF S s) (packF S l))
      (testCost S.length b d) (Up r s l) := by
  apply Checks.mono _ (up_scan v w e)
  unfold cmpCost testCost
  have t := Nat.mul_le_mul_left d (show 2*b+3 ≤ 2*b+2*S.length+8 by omega)
  rw [Nat.add_mul d]
  omega

end IK.Indexed
