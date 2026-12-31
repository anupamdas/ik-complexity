import IK.SelectModel
/-! Symbol and modal-depth estimates for the selector compiler. -/
namespace IK.Select
open F
variable {α β : Type} {a b : F α} {i j n : Nat}

def Cost (a : F α) (k : Nat) := a.md = 0 ∧ a.len ≤ k
namespace Cost

theorem lit (x : α) : Cost (atom x) 1 := ⟨rfl,Nat.le_refl _⟩
theorem tt : Cost (top : F α) 3 := ⟨rfl,Nat.le_refl _⟩
theorem ff : Cost (bot : F α) 1 := ⟨rfl,Nat.le_refl _⟩
theorem up (h : Cost a i) (e : i ≤ j) : Cost a j := ⟨h.1,Nat.le_trans h.2 e⟩
theorem both (u : Cost a i) (v : Cost b j) : Cost (conj a b) (1+i+j) :=
  ⟨by simp [md,u.1,v.1],Nat.add_le_add (Nat.add_le_add_left u.2 _) v.2⟩
theorem either (u : Cost a i) (v : Cost b j) : Cost (disj a b) (1+i+j) :=
  ⟨by simp [md,u.1,v.1],Nat.add_le_add (Nat.add_le_add_left u.2 _) v.2⟩
theorem arr (u : Cost a i) (v : Cost b j) : Cost (impl a b) (1+i+j) :=
  ⟨by simp [md,u.1,v.1],Nat.add_le_add (Nat.add_le_add_left u.2 _) v.2⟩
theorem allOf {f : β → F α} (l : List β) (h : ∀ t ∈ l, Cost (f t) i) :
    Cost (each l f) (l.length*(i+1)+3) := by
  induction l with
  | nil => exact tt.up (by simp)
  | cons a t ih =>
    have g := (h a List.mem_cons_self).both (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))
    exact g.up (by rw [List.length_cons,Nat.succ_mul]; omega)
theorem anyOf {f : β → F α} (l : List β) (h : ∀ t ∈ l, Cost (f t) i) :
    Cost (someF l f) (l.length*(i+1)+1) := by
  induction l with
  | nil => exact ff.up (by simp)
  | cons a t ih =>
    have g := (h a List.mem_cons_self).either (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))
    exact g.up (by rw [List.length_cons,Nat.succ_mul]; omega)
end Cost

theorem var_size (a : F (Sym α n)) : (dataList a).length ≤ a.len := by
  induction a with
  | atom b => cases b <;> simp [dataList,len]
  | _ => simp only [dataList,len,List.length_append,List.length_nil]; omega

theorem re_len (a : F α) (f : α → β) : (a.rename f).len = a.len := by
  induction a <;> simp [F.rename,len, *]

theorem copy_size (l : List α) : (each l copy).len = 10*l.length+3 ∧ (each l copy).md ≤ 1 := by
  induction l with
  | nil => exact ⟨rfl,by apply of_decide_eq_true; rfl⟩
  | cons a t ih =>
    change 1 + 9 + (each t copy).len = _ ∧ max 1 (each t copy).md ≤ 1
    rw [List.length_cons,Nat.mul_succ]; omega

theorem compiled {a : F (Sym α n)} (s : α) (h : a.md = 0) :
    (query s a).md = 1 ∧ (query s a).len ≤ 11*a.len + 26*n + 30 := by
  have b : Cost (each (List.range n) (@branching α)) (n*26+3) := by
    simpa only [List.length_range] using
      (Cost.allOf (f:=@branching α) (i:=25) (List.range n) (fun _ _ => ⟨rfl,by apply of_decide_eq_true; rfl⟩))
  obtain ⟨c,d⟩ := copy_size (dataList a)
  have t := var_size a
  obtain ⟨m,l⟩ := b
  simp only [query,body,child,len,md,re_len,IPC.md_rename,h,c,m]
  omega
end IK.Select
