import IK.IndexedEncode
/-! Preorder walks with a saved path. "require" checks every position,
"seek" tries every possible image of the distinguished occurrence. -/
namespace IK.Indexed
open Profiles IndexedZero Resource
variable {α : Type} [DecidableEq α] {S : List (F α)} {a : F α}
  {l s : Forest α} {r b d h : Nat} {e : Env} {w : Want}

def PointOK (S : List (F α)) (b d i : Nat) (s : Forest α) :=
  Trail S b i s ∧ i+s.length = d+1 ∧ Sized S i b (hd s)

omit [DecidableEq α] in
theorem atPoint {p : Code α} (z : Sized S r b p) (tr : Trail S b (r+1) s)
    (n : r+s.length = d) : PointOK S b d r (p::s) :=
  ⟨⟨z,tr⟩,by simp; omega,z⟩

def walkCost (b d : Nat) := (d+1)*(b+3)+b+2

theorem anyCons {β : Type} {p : β} {l : List β} {P : β → Prop} :
    (∃ x ∈ p::l, P x) ↔ P p ∨ ∃ x ∈ l, P x := by
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

section
variable {G : Nat → Forest α → Prop}


theorem walk_forall
    (point : ∀ i t, PointOK S b d i t →
      Checks (step (input S a)) (.allRows e i (packF S t) (input S a).ids) h (G i t))
    (sz : ∀ p ∈ l, Sized S r b p) (len : l.length ≤ b)
    (tr : Trail S b (r+1) s) (n : r+s.length = d) :
    Checks (step (input S a)) (.walk (.require e) r (packF S l) (packF S s))
      (h+r*(b+3)+2+l.length) (∀ p ∈ l, ∀ z ∈ visit r p s, G z.1 z.2) := by
  induction r generalizing l s with
  | zero =>
    induction l with
    | nil =>
      simp only [List.length_nil,Nat.add_zero]
      refine Checks.stop (a:=true) (by rfl) ?_
      simp [Mode.empty]
    | cons p l tail =>
      have u := sz p List.mem_cons_self
      have v := tail (fun q m => sz q (List.mem_cons_of_mem _ m)) (by simp at len; omega)
      have t := point _ _ (atPoint u tr n)
      have here : Checks (step (input S a)) (.here (.require e) 0 (enc S p) (packF S s))
          (h+0*(b+3)+2) (∀ z ∈ visit 0 p s, G z.1 z.2) := by
        simp only [visit,List.forall_mem_singleton]
        refine Checks.mono (h:=h+1) (by omega) (Checks.go ?_ t)
        rfl
      simp only [List.forall_mem_cons,List.length_cons]
      refine Checks.both ?_ (Checks.mono ?_ here) v
      · rfl
      · exact Nat.le_add_right _ _
  | succ r ih =>
    induction l with
    | nil =>
      simp only [List.length_nil,Nat.add_zero]
      refine Checks.stop (a:=true) (by rfl) ?_
      simp [Mode.empty]
    | cons p l tail =>
      have u := sz p List.mem_cons_self
      have v := tail (fun q m => sz q (List.mem_cons_of_mem _ m)) (by simp at len; omega)
      have t := point _ _ (atPoint u tr n)
      have here : Checks (step (input S a)) (.here (.require e) (r+1) (enc S p) (packF S s))
          (h+(r+1)*(b+3)+2) (∀ z ∈ visit (r+1) p s, G z.1 z.2) := by
        have ⟨_,f,g⟩ := u
        have ks := (f.member g).2.1
        have w' := ih (l:=kids p) (s:=p::s) (fun q m => ⟨_,ks,m⟩) ks.length
          ⟨u,tr⟩ (by simp; omega)
        have eq : step (input S a) (.here (.require e) (r+1) (enc S p) (packF S s)) =
            .fork .both (.allRows e (r+1) (packF S (p::s)) (input S a).ids)
              (.walk (.require e) r (packF S (Profiles.kids p)) (packF S (p::s))) := by
          rw [← enc_cs]; rfl
        have j := Checks.both eq (t.mono (show h ≤ h+r*(b+3)+2+(Profiles.kids p).length by omega)) w'
        apply Checks.iff _ (j.mono (by have := ks.length; rw [Nat.succ_mul]; omega))
        simp only [visit,List.forall_mem_cons,anyCons,List.mem_flatMap]
        apply and_congr Iff.rfl
        constructor
        · rintro u z ⟨c,m,v⟩; exact u c m z v
        · intro u c m z v; exact u z ⟨c,m,v⟩
      simp only [List.forall_mem_cons,List.length_cons]
      refine Checks.both ?_ (Checks.mono ?_ here) v
      · rfl
      · exact Nat.le_add_right _ _

theorem walk_exists
    (point : ∀ i t, PointOK S b d i t →
      Checks (step (input S a)) (.matchAt w i (packF S t)) h (G i t))
    (sz : ∀ p ∈ l, Sized S r b p) (len : l.length ≤ b)
    (tr : Trail S b (r+1) s) (n : r+s.length = d) :
    Checks (step (input S a)) (.walk (.seek w) r (packF S l) (packF S s))
      (h+r*(b+3)+2+l.length) (∃ p ∈ l, ∃ z ∈ visit r p s, G z.1 z.2) := by
  induction r generalizing l s with
  | zero =>
    induction l with
    | nil =>
      simp only [List.length_nil,Nat.add_zero]
      refine Checks.stop (a:=false) (by rfl) ?_
      simp [Mode.empty]
    | cons p l tail =>
      have u := sz p List.mem_cons_self
      have v := tail (fun q m => sz q (List.mem_cons_of_mem _ m)) (by simp at len; omega)
      have t := point _ _ (atPoint u tr n)
      have here : Checks (step (input S a)) (.here (.seek w) 0 (enc S p) (packF S s))
          (h+0*(b+3)+2) (∃ z ∈ visit 0 p s, G z.1 z.2) := by
        simp only [visit,List.mem_singleton,exists_eq_left]
        refine Checks.mono (h:=h+1) (by omega) (Checks.go ?_ t)
        rfl
      simp only [anyCons,List.length_cons]
      refine Checks.either ?_ (Checks.mono ?_ here) v
      · rfl
      · exact Nat.le_add_right _ _
  | succ r ih =>
    induction l with
    | nil =>
      simp only [List.length_nil,Nat.add_zero]
      refine Checks.stop (a:=false) (by rfl) ?_
      simp [Mode.empty]
    | cons p l tail =>
      have u := sz p List.mem_cons_self
      have v := tail (fun q m => sz q (List.mem_cons_of_mem _ m)) (by simp at len; omega)
      have t := point _ _ (atPoint u tr n)
      have here : Checks (step (input S a)) (.here (.seek w) (r+1) (enc S p) (packF S s))
          (h+(r+1)*(b+3)+2) (∃ z ∈ visit (r+1) p s, G z.1 z.2) := by
        have ⟨_,f,g⟩ := u
        have ks := (f.member g).2.1
        have w' := ih (l:=kids p) (s:=p::s) (fun q m => ⟨_,ks,m⟩) ks.length
          ⟨u,tr⟩ (by simp; omega)
        have eq : step (input S a) (.here (.seek w) (r+1) (enc S p) (packF S s)) =
            .fork .either (.matchAt w (r+1) (packF S (p::s)))
              (.walk (.seek w) r (packF S (Profiles.kids p)) (packF S (p::s))) := by
          rw [← enc_cs]; rfl
        have j := Checks.either eq (t.mono (show h ≤ h+r*(b+3)+2+(Profiles.kids p).length by omega)) w'
        apply Checks.iff _ (j.mono (by have := ks.length; rw [Nat.succ_mul]; omega))
        simp only [visit,List.forall_mem_cons,anyCons,List.mem_flatMap]
        apply or_congr Iff.rfl
        constructor
        · rintro ⟨c,m,z,v,g⟩; exact ⟨z,⟨c,m,v⟩,g⟩
        · rintro ⟨z,⟨c,m,v⟩,g⟩; exact ⟨c,m,z,v,g⟩
      simp only [anyCons,List.length_cons]
      refine Checks.either ?_ (Checks.mono ?_ here) v
      · rfl
      · exact Nat.le_add_right _ _

end
end IK.Indexed
