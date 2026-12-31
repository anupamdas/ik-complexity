import IK.Diagrams
/-! One protected path. A fold keeps the root label, dominates
the original, and takes each retained child from the original tree. -/
namespace IK.Diagram
open Profiles F
variable {α : Type} {d i : Nat} {s t : List (Code α)} {p q : Code α}

def Separate (i : Nat) (l : List (Code α)) :=
  l.Pairwise fun a b => ¬Dom i a b ∧ ¬Dom i b a

theorem maximal_list (i : Nat) (s : List (Code α)) :
    ∃ t, t ⊆ s ∧ Separate i t ∧ ∀ a ∈ s, ∃ b ∈ t, Dom i a b := by
  classical
  induction s with
  | nil => exact ⟨[],fun _ h => h,by simp [Separate],by simp⟩
  | cons p l ih =>
    obtain ⟨t,sub,pw,all⟩ := ih
    by_cases g : ∃ q ∈ t, Dom i p q
    · refine ⟨t,fun _ e => List.mem_cons_of_mem _ (sub e),pw,?_⟩
      intro c m
      rcases List.mem_cons.mp m with rfl|e
      · exact g
      · exact all c e
    · let r := t.filter (fun q => decide (¬Dom i q p))
      have keep : ∀ q, q ∈ r ↔ q ∈ t ∧ ¬Dom i q p := by simp [r]
      refine ⟨p::r,?_,List.pairwise_cons.mpr ⟨?_,?_⟩,?_⟩
      · intro x h
        exact List.mem_cons.mpr ((List.mem_cons.mp h).imp id (fun e => sub ((keep x).mp e).1))
      · intro x h
        have v := (keep x).mp h
        exact ⟨fun k => g ⟨x,v.1,k⟩,v.2⟩
      · exact List.Pairwise.sublist List.filter_sublist pw
      · intro x h
        rcases List.mem_cons.mp h with rfl|m
        · exact ⟨_,List.mem_cons_self,dom_self _ _⟩
        · obtain ⟨y,e,k⟩ := all x m
          by_cases yp : Dom i y p
          · exact ⟨p,List.mem_cons_self,dom_trans k yp⟩
          · exact ⟨y,List.mem_cons_of_mem _ ((keep y).mpr ⟨e,yp⟩),k⟩

def Fold : Nat → Code α → Code α → Prop
 | 0,p,q => lab p = lab q
 | i+1,p,q => lab p = lab q ∧ Dom (i+1) p q ∧
     ∀ b ∈ kids q, ∃ a ∈ kids p, Fold i a b

theorem Fold.label (h : Fold i p q) : lab p = lab q := by
  cases i with
  | zero => exact h
  | succ => exact h.1

theorem Fold.up (h : Fold i p q) : Dom i p q := by
  cases i with
  | zero =>
    change lab p ⊆ lab q
    rw [h.label]; exact fun _ e => e
  | succ => exact h.2.1

theorem Fold.rev (h : Fold i p q) : Dom i q p := by
  induction i generalizing p q with
  | zero =>
    change lab q ⊆ lab p
    rw [h.label]; exact fun _ e => e
  | succ i ih =>
    refine ⟨by rw [h.label]; exact fun _ e => e,?_⟩
    intro b m
    obtain ⟨a,k,u⟩ := h.2.2 b m
    exact ⟨a,k,ih u⟩

inductive Shape : Nat → Bool → Code α → Prop
  | leaf (l : List (F α)) (b) : Shape 0 b (.node l [])
  | plain {i} (l : List (F α)) (b) {cs} : Separate i cs →
      (∀ a ∈ cs, Shape i false a) → Shape (i+1) b (.node l cs)
  | marked {i} (l : List (F α)) {cs a} : Shape i true a → Separate i cs →
      (∀ c ∈ cs, Shape i false c) → (∀ c ∈ cs, ¬Dom i c a) → Shape (i+1) true (.node l (a::cs))

theorem mark (h : Shape i false p) : Shape i true p := by
  cases h with
  | leaf => exact .leaf _ _
  | plain _ _ a b => exact .plain _ _ a b

theorem prune_plain (i) (p : Code α) : ∃ q, Fold i p q ∧ Shape i false q := by
  induction i generalizing p with
  | zero => exact ⟨.node (lab p) [],rfl,.leaf _ _⟩
  | succ i ih =>
    obtain ⟨f,h⟩ := Classical.skolem.mp ih
    obtain ⟨w,sub,sep,g⟩ := maximal_list i ((kids p).map f)
    have src (a) (k : a ∈ w) : ∃ b ∈ kids p, f b = a := List.mem_map.mp (sub k)
    refine ⟨.node (lab p) w,⟨rfl,⟨fun _ e => e,?_⟩,?_⟩,.plain _ _ sep ?_⟩
    · intro a m
      obtain ⟨b,t,u⟩ := g (f a) (List.mem_map_of_mem m)
      exact ⟨b,t,dom_trans (Fold.up (h a).1) u⟩
    · intro b m
      obtain ⟨a,z,rfl⟩ := src b m
      exact ⟨a,z,(h a).1⟩
    · intro b m
      obtain ⟨a,_,rfl⟩ := src b m
      exact (h a).2

theorem prune_parent {a b : Code α} (e : a ∈ kids p) (h : Fold i a b) (g : Shape i true b) :
    ∃ q, Fold (i+1) p q ∧ Shape (i+1) true q ∧ b ∈ kids q := by
  classical
  obtain ⟨q,f,j⟩ := prune_plain (i+1) p
  cases j with
  | plain l _ sep un =>
    rename_i cs
    let r := cs.filter (fun c => decide (¬Dom i c b))
    have keep : ∀ c, c ∈ r ↔ c ∈ cs ∧ ¬Dom i c b := by simp [r]
    refine ⟨.node l (b::r),⟨f.label,⟨fun _ t => f.up.1 t,?_⟩,?_⟩,
      .marked _ g (List.Pairwise.sublist List.filter_sublist sep) ?_ ?_,List.mem_cons_self⟩
    · intro c k
      obtain ⟨v,m,u⟩ := f.up.2 c k
      by_cases vb : Dom i v b
      · exact ⟨b,List.mem_cons_self,dom_trans u vb⟩
      · exact ⟨v,List.mem_cons_of_mem _ ((keep v).mpr ⟨m,vb⟩),u⟩
    · intro c k
      rcases List.mem_cons.mp k with rfl|m
      · exact ⟨a,e,h⟩
      · exact f.2.2 c ((keep c).mp m).1
    · intro c k
      obtain ⟨m,u⟩ := (keep c).mp k
      exact un c m
    · exact fun c k => ((keep c).mp k).2

def small (d : Nat) (A : Fam α) : Fam α :=
  fun q => Shape d true q ∧ ∃ p, A p ∧ Fold d p q

variable {A : Fam α}

theorem restore (o : Occ d (small d A) i t) :
    ∃ s, Occ d A i s ∧ Up i t s ∧ Fold i (hd s) (hd t) := by
  induction o with
  | root h =>
    obtain ⟨_,p,k,f⟩ := h
    exact ⟨_,.root k,⟨f.rev,True.intro⟩,f⟩
  | down _ e ih =>
    obtain ⟨s,o,u,h⟩ := ih
    obtain ⟨a,m,f⟩ := h.2.2 _ e
    exact ⟨_,.down o m,⟨Fold.rev f,u⟩,f⟩

theorem protect (o : Occ d A i s) (g : Fold i (hd s) q) (j : Shape i true q) :
    ∃ t, Occ d (small d A) i t ∧ Up i s t ∧ hd t = q := by
  induction o generalizing q with
  | root e => exact ⟨[q],.root ⟨j,_,e,g⟩,⟨g.up,True.intro⟩,rfl⟩
  | down _ m ih =>
    obtain ⟨r,f,k,e⟩ := prune_parent m g j
    obtain ⟨t,v,u,z⟩ := ih f k
    rw [← z] at e
    exact ⟨_,.down v e,⟨g.up,u⟩,rfl⟩

theorem keep_node (o : Occ d A i s) :
    ∃ t, Occ d (small d A) i t ∧ Up i s t ∧ lab (hd s) = lab (hd t) := by
  obtain ⟨q,g,h⟩ := prune_plain i (hd s)
  obtain ⟨t,v,e,z⟩ := protect o g (mark h)
  exact ⟨t,v,e,by rw [z,g.label]⟩

theorem Fold.local_ok (f : Fold i p q) {a} (k : a.md ≤ i) (h : Local p a) :
    Local q a := by
  cases a with
  | box a =>
    cases i with
    | zero => simp [md] at k
    | succ i =>
      intro e b m
      obtain ⟨c,l,g⟩ := f.2.2 b m
      rw [← Fold.label g]
      exact h (by rwa [f.label]) c l
  | dia a =>
    cases i with
    | zero => simp [md] at k
    | succ i =>
      rw [Local,← f.label]
      constructor
      · intro t
        obtain ⟨c,l,g⟩ := h.mp t
        obtain ⟨b,m,u⟩ := f.up.2 c l
        exact ⟨b,m,labels (s:=[c]) (t:=[b]) (i:=i) ⟨u,True.intro⟩ g⟩
      · rintro ⟨b,m,g⟩
        obtain ⟨c,l,u⟩ := f.2.2 b m
        exact h.mpr ⟨c,l,by rwa [Fold.label u]⟩
  | _ => simp only [Local,f.label] at h ⊢ <;> first | exact h | trivial

/-- The box case protects the offending child, which need not be maximal. -/
theorem prune_closed {S : List (F α)} (h : Closed S d A) : Closed S d (small d A) := by
  intro i t o a m k
  obtain ⟨s,w,u,f⟩ := restore o
  obtain ⟨v,q⟩ := h w a m k
  refine ⟨f.local_ok k v,?_⟩
  cases a with
  | impl a b =>
    intro g
    obtain ⟨l,p,e,r,z⟩ := q (by rwa [f.label])
    obtain ⟨l',p',e',eq⟩ := keep_node p
    exact ⟨l',p',up_trans (up_trans u e) e',by rwa [← eq],by rwa [← eq]⟩
  | box a =>
    cases i with
    | zero => simp [md] at k
    | succ i =>
      intro g
      obtain ⟨l,p,e,c,r,z⟩ := q (by rwa [f.label])
      obtain ⟨c',b,j⟩ := prune_plain i c
      obtain ⟨y,g',h',child⟩ := prune_parent r b (mark j)
      obtain ⟨l',p',e',eq⟩ := protect p g' h'
      exact ⟨l',p',up_trans (up_trans u e) e',c',by rwa [eq],by rwa [← b.label]⟩
  | _ => trivial

/-- Lemma 3.3, the semantic equivalence with the restricted search space. -/
theorem pruned_characterisation {S : List (F α)} (a : F α) (ha : a.subs ⊆ S)
    (cl : Stock S) (k : a.md ≤ d) :
    (¬Valid .k a) ↔ ∃ B : Fam α, Closed S d B ∧ (∀ p, B p → Shape d true p) ∧
        ∃ p, B p ∧ a ∉ lab p := by
  constructor
  · intro h
    obtain ⟨p,m,f⟩ := (elimination a ha cl k).mp h
    have z := stabilises S d (cards S.length d+1)
    rw [count_codes] at z
    let l := elim S d (cards S.length d+1)
    have g : Closed S d (contains l) := stable_closed _ (z.resolve_right (by omega))
    obtain ⟨q,b,u⟩ := prune_plain d p
    exact ⟨small d (contains l),prune_closed g,fun _ e => e.1,
      q,⟨mark u,p,m,b⟩,by rwa [← b.label]⟩
  · rintro ⟨B,h,_,p,m,f⟩ v
    exact f ((truth h a ha (.root m) k).mp (v (world d B) trivial _))
end IK.Diagram
