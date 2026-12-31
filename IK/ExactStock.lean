import IK.ExactSyntax
namespace IK.Exact
open F Select Round P
variable {n : Nat}

theorem each_pure {f : Nat → F A} (h : ∀ i, (f i).md = 0) (l : List Nat) :
    (each l f).md = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => change max (f i).md (each l f).md = 0; rw [h,ih]; rfl

theorem eq_pure (n : Nat) : (eqTest n).md = 0 := each_pure (by intro; rfl) _
theorem next_pure (n : Nat) : (nextTest n).md = 0 := by
  have t := each_pure (f := move) (by intro; rfl) (List.range (n-1))
  change max 0 (max (each _ move).md 0) = 0
  rw [t]; rfl

theorem arg_pure (n : Nat) (d : Demand) : (arg n d).md = 0 := by
  cases d with
  | read _ _ _ k => cases k <;> simp [arg,md,eq_pure,next_pure]
  | _ => rfl

theorem P.depth (p : P) (n) : (p.emit n).md ≤ 1 := by
  induction p <;> simp [emit,md,bit,arg_pure, *] <;> omega

def scope (n : Nat) : F A → Prop
 | box a => a = G n ∨ ∃ p, a = bit p
 | dia a => ∃ d, a = arg n d
 | _ => True

theorem pure_scope {a : F A} (e : a.md = 0) : ∀ x ∈ a.subs, scope n x := by
  induction a with
  | atom | bot => simp [subs,scope]
  | box | dia => simp [md] at e
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at e
    intro x h
    rcases List.mem_cons.mp h with rfl|e
    · trivial
    exact (List.mem_append.mp e).elim (i (by omega) _) (j (by omega) _)

theorem P.scope (p : P) : ∀ x ∈ (p.emit n).subs, Exact.scope n x := by
  induction p with
  | atVar | ff => simp [emit,subs,Exact.scope]
  | always p =>
    intro x h
    rcases List.mem_cons.mp h with rfl|e
    · exact Or.inr ⟨p,rfl⟩
    · exact pure_scope (a:=bit p) rfl x e
  | seek d =>
    intro x h
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨d,rfl⟩
    · exact pure_scope (arg_pure n d) x e
  | both _ _ i j | either _ _ i j | arr _ _ i j =>
    intro x h
    rcases List.mem_cons.mp h with rfl|e
    · trivial
    exact (List.mem_append.mp e).elim (i _) (j _)

theorem psi_scope (n) : ∀ x ∈ (psi n).subs, scope n x := by
  have g : ∀ x ∈ (G n).subs, scope n x := P.scope _
  intro x h
  simp only [psi,subs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl | (rfl | rfl) | (rfl | h) | rfl | h) | rfl <;> first | exact g _ h | exact Or.inl rfl | trivial

def hasSub (n : Nat) (p : P) (a : F A) := a ∈ (p.emit n).subs
variable {p q : P} {a : F A}
theorem bl (h : hasSub n p a) : hasSub n (both p q) a :=
  List.mem_cons_of_mem _ (List.mem_append_left _ h)
theorem br (h : hasSub n q a) : hasSub n (both p q) a :=
  List.mem_cons_of_mem _ (List.mem_append_right _ h)
theorem al (h : hasSub n p a) : hasSub n (arr p q) a :=
  List.mem_cons_of_mem _ (List.mem_append_left _ h)
theorem ar (h : hasSub n q a) : hasSub n (arr p q) a :=
  List.mem_cons_of_mem _ (List.mem_append_right _ h)
theorem er (h : hasSub n q a) : hasSub n (either p q) a :=
  List.mem_cons_of_mem _ (List.mem_append_right _ h)
theorem suball {α : Type} {i : α} {l : List α} {f : α → P} (t : i ∈ l)
    (h : hasSub n (f i) a) : hasSub n (all l f) a := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp t with rfl|t
    · exact bl h
    · exact br (ih t)
theorem inside (h : hasSub n (program n) a) : a ∈ (psi n).subs := by
  change a ∈ (G n).subs at h
  simp [psi,subs,h]
theorem dia_mem (d) : hasSub n (seek d) (dia (arg n d)) := mem_subs _
theorem box_mem (p) : hasSub n (expose p) (box (bit p)) := ar (q:=always p) (mem_subs _)
theorem global (n) : box (G n) ∈ (psi n).subs := by simp [psi,subs]

def bounded (n : Nat) : Flag → Prop
 | .full => True
 | .m i _ | .g i _ => i < n

theorem flag_mem {p} (h : bounded n p) : box (bit p) ∈ (psi n).subs := by
  apply inside; apply bl; cases p with
  | full => exact bl (box_mem _)
  | m i v => exact br (suball (List.mem_range.mpr h) (bl (suball (has v) (bl (box_mem _)))))
  | g i v => exact br (suball (List.mem_range.mpr h) (bl (suball (has v) (br (box_mem _)))))

def stated (n : Nat) (d : Demand) := dia (arg n d) ∈ (psi n).subs
theorem alive (n) : stated n .alive :=
  inside (br (bl (ar (br (br (ar (bl (dia_mem _))))))))
theorem escape (n) : stated n .escape :=
  inside (br (bl (ar (br (br (ar (br (bl (al (dia_mem _))))))))))
theorem relay_mem (h : hasSub n relay a) : a ∈ (psi n).subs :=
  inside (br (br (br (bl h))))
theorem incoming (n) : stated n .incoming :=
  relay_mem (ar (br (br (ar (bl (al (dia_mem _)))))))
theorem letter_mem (n c) : stated n (.letter c) := by
  let b : Pair := (false,!c.1)
  apply relay_mem
  apply ar; apply br; apply br; apply ar; apply br
  apply suball (contains b); apply suball (contains c)
  have e : b.2 ≠ c.1 := by simp [b]
  rw [if_neg e]
  exact al (br (dia_mem _))
theorem choice_mem (h v) {j : Nat} (t : j < n) : stated n (.choose h j v) := by
  apply inside; apply br; apply br; apply br; apply br; apply bl
  apply suball (has h)
  cases j with
  | zero => exact bl (ar (er (suball (has v) (dia_mem _))))
  | succ j => exact br (suball (List.mem_range.mpr (show j < n-1 by omega))
      (ar (suball (has v) (dia_mem _))))
theorem read_mem (n h b c k) (t : Binary.ok b c) : stated n (.read h b c k) := by
  apply inside; apply br; apply br; apply br; apply br; apply br; apply br
  apply suball (has h); apply ar; apply suball (contains b); apply suball (contains c)
  rw [if_pos ((ok_iff ..).mpr t)]
  exact suball (has k) (al (dia_mem _))
end IK.Exact
