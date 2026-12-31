import IK.Classes
/-! Uniqueness up to reordering the children and the bound K in Lemma 3.3. -/
namespace IK.Diagram
open Profiles Classical
variable {α β : Type} {S : List (F α)} {p q a b : Code α} {i d : Nat}
  {l r t : List (Code α)}

theorem Separate.eq (h : Separate i l) (m : a ∈ l) (n : b ∈ l) (e : Dom i a b) :
    a = b := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp m with rfl|g <;> rcases List.mem_cons.mp n with rfl|j
    · rfl
    · exact False.elim ((u _ j).1 e)
    · exact False.elim ((u _ g).2 e)
    · exact ih v g j

def Across (i : Nat) (l r : List (Code α)) := ∀ a ∈ l, ∃ b ∈ r, Dom i a b

theorem maximal_match (h : Separate i l) (f : Across i l r) (g : Across i r l)
    (a) (m : a ∈ l) : ∃ b ∈ r, Same i a b := by
  obtain ⟨b,n,u⟩ := f a m
  obtain ⟨c,k,v⟩ := g b n
  have eq := h.eq m k (dom_trans u v)
  subst c
  exact ⟨b,n,u,v⟩

/-- Bijection of sibling sets at each level, preserving root labels.
For pruned trees there is at most one sibling of any given class. -/
def Iso : Nat → Code α → Code α → Prop
 | 0,p,q => Same 0 p q
 | i+1,p,q => Same (i+1) p q ∧
   (∀ a ∈ kids p, ∃ b ∈ kids q, Iso i a b) ∧
   (∀ b ∈ kids q, ∃ a ∈ kids p, Iso i a b)

theorem Iso.same (e : Iso i p q) : Same i p q := by
  cases i with
  | zero => exact e
  | succ => exact e.1

theorem plain_iso (u : Shape i false p) (v : Shape i false q) (e : Same i p q) :
    Iso i p q := by
  induction i generalizing p q with
  | zero => exact e
  | succ i ih =>
    cases u with
    | plain _ _ sl hl =>
      cases v with
      | plain _ _ sr hr =>
        refine ⟨e,?_,?_⟩
        · intro a m
          obtain ⟨b,n,g⟩ := maximal_match sl e.1.2 e.2.2 a m
          exact ⟨b,n,ih (hl a m) (hr b n) g⟩
        · intro b n
          obtain ⟨a,m,g⟩ := maximal_match sr e.2.2 e.1.2 b n
          exact ⟨a,m,ih (hl a m) (hr b n) g.symm⟩

inductive Route (S : List (F α)) : Nat → Code α → List (Code α) → Prop
 | stop {i p} : Shape i false p → Route S i p []
 | step {i a t cs} (L) : Route S i a t → Separate i cs →
     (∀ c ∈ cs, Shape i false c) → (∀ c ∈ cs, ¬Dom i c a) →
     Route S (i+1) (.node L (a::cs)) (rep S i a::t)

theorem without_head (g : ∀ c ∈ l, ¬Dom i c a) (e : Same i a b)
    (f : Across i (a::l) (b::r)) : Across i l r := by
  intro x m
  obtain ⟨y,n,v⟩ := f x (List.mem_cons_of_mem _ m)
  rcases List.mem_cons.mp n with rfl|k
  · exact False.elim (g _ m (dom_trans v e.2))
  · exact ⟨y,k,v⟩

theorem route_iso (u : Route S i p t) (v : Route S i q t) (f : Fits S i p)
    (g : Fits S i q) (e : Same i p q) : Iso i p q := by
  induction u generalizing q with
  | stop h =>
    cases v with
    | stop k => exact plain_iso h k e
  | @step i a t cs L pa sl hl gl ih =>
    generalize he : rep S i a::t = z at v
    cases v with
    | stop => contradiction
    | @step _ b t' ds _ pb sr hr gr =>
      obtain ⟨heq,rfl⟩ := List.cons.inj he
      have fa := f.2 a List.mem_cons_self
      have gb := g.2 b List.mem_cons_self
      have ab : Same i a b := by
        have h := rep_same fa
        rw [heq] at h
        exact h.trans (rep_same gb).symm
      have near := ih pb fa gb ab
      have fr := without_head gl ab (r:=ds) e.1.2
      have bk := without_head gr ab.symm (r:=cs) e.2.2
      refine ⟨e,?_,?_⟩
      · intro x m
        rcases List.mem_cons.mp m with rfl|k
        · exact ⟨_,List.mem_cons_self,near⟩
        obtain ⟨y,n,w⟩ := maximal_match sl fr bk x k
        exact ⟨_,List.mem_cons_of_mem _ n,plain_iso (hl x k) (hr y n) w⟩
      · intro y n
        rcases List.mem_cons.mp n with rfl|k
        · exact ⟨_,List.mem_cons_self,near⟩
        obtain ⟨x,m,w⟩ := maximal_match sr bk fr y k
        exact ⟨_,List.mem_cons_of_mem _ m,plain_iso (hl x m) (hr y k) w.symm⟩

def routes (S : List (F α)) : Nat → List (List (Code α))
 | 0 => [[]]
 | i+1 => [] :: cross List.cons (codes S i) (routes S i)

theorem nil_route (S : List (F α)) (i) : [] ∈ routes S i := by cases i <;> simp [routes]

theorem get_route (S : List (F α)) (u : Shape i true p) :
    ∃ t ∈ routes S i, Route S i p t := by
  induction i generalizing p with
  | zero =>
    cases u
    exact ⟨[],nil_route _ _,.stop (.leaf _ _)⟩
  | succ i ih =>
    cases u with
    | plain L _ sl hl => exact ⟨[],nil_route _ _,.stop (.plain L _ sl hl)⟩
    | marked L h sl hl gl =>
      obtain ⟨t,m,w⟩ := ih h
      exact ⟨_,List.mem_cons_of_mem _ (cross_mem List.cons (rep_mem S i _) m),.step L w sl hl gl⟩

theorem routes_le (S : List (F α)) (i n : Nat) (hn : 0 < n)
    (h : ∀ j, j < i → cards S.length j ≤ n) : (routes S i).length ≤ (i+1)*n^i := by
  induction i with
  | zero => simp [routes]
  | succ i ih =>
    rw [routes,List.length_cons,cross_length,count_codes]
    have v := Nat.mul_le_mul (h i (by omega)) (ih (fun j k => h j (by omega)))
    have eq : n * ((i+1) * n^i) = (i+1) * n^(i+1) := by
      rw [Nat.pow_succ,Nat.mul_comm n,Nat.mul_assoc]
    rw [eq] at v
    have := Nat.pow_pos (n:=i+1) hn
    rw [Nat.succ_mul (i+1)]
    omega

theorem cards_mono (n : Nat) {i j : Nat} (h : i ≤ j) : cards n i ≤ cards n j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [cards]
    have := Nat.lt_two_pow_self (n:=n + cards n j)
    omega

theorem nodup_le {s t : List β} (h : s.Nodup) (u : s ⊆ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    have e := u List.mem_cons_self
    obtain ⟨k,v⟩ := List.nodup_cons.mp h
    have q := ih (t:=t.erase a) v (by
      intro b m
      exact (List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr
        (u (List.mem_cons_of_mem a m)))
    rw [List.length_erase_of_mem e] at q
    have := List.length_pos_of_mem e
    simp only [List.length_cons]; omega

/-- The number of possible marked routes is a sharper bound than K. -/
theorem route_count (stock : ∀ p ∈ l, Fits S i p)
    (pruned : ∀ p ∈ l, Shape i true p)
    (cls : ∀ p ∈ l, ∀ q ∈ l, Same i p q)
    (dist : l.Pairwise fun p q => ¬Iso i p q) :
    l.length ≤ (routes S i).length := by
  have aux (p : Code α) : ∃ t, p ∈ l → t ∈ routes S i ∧ Route S i p t := by
    by_cases h : p ∈ l
    · obtain ⟨t,m,w⟩ := get_route S (pruned p h)
      exact ⟨t,fun _ => ⟨m,w⟩⟩
    · exact ⟨[],fun e => False.elim (h e)⟩
  obtain ⟨f,w⟩ := Classical.skolem.mp aux
  have sub : l.map f ⊆ routes S i := by
    intro t m
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
    exact (w p h).1
  have uniq : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ dist
    intro p q a b e r
    have v := (w p a).2
    rw [r] at v
    exact e (route_iso v (w q b).2 (stock p a) (stock q b) (cls p a q b))
  have k := nodup_le uniq sub
  rw [List.length_map] at k
  exact k

def slots (n : Nat) : Nat → Nat
 | 0 => 1
 | i+1 => runs n i + 1

theorem slot_length (S : List (F α)) (i) : (routes S i).length = slots S.length i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [routes,List.length_cons,cross_length,count_codes,ih,slots]
    cases i <;> simp [slots,runs,Nat.mul_comm]

/-- Any list of pairwise non-isomorphic pruned trees in one class
has the asserted bound. Child lists are regarded as unordered. -/
theorem representatives (stock : ∀ p ∈ l, Fits S (d+1) p)
    (pruned : ∀ p ∈ l, Shape (d+1) true p)
    (cls : ∀ p ∈ l, ∀ q ∈ l, Same (d+1) p q)
    (dist : l.Pairwise fun p q => ¬Iso (d+1) p q) :
    l.length ≤ (d+1+1) * (cards S.length d)^(d+1) := by
  have k := route_count stock pruned cls dist
  exact Nat.le_trans k (routes_le _ _ _ (by cases d <;> simp [cards,Nat.pow_pos])
    (fun _ m => cards_mono _ (Nat.le_of_lt_succ m)))

theorem sibling_classes {flag} (h : Shape (i+1) flag p) :
    (kids p).Pairwise (fun a b => ¬Same i a b) := by
  cases h with
  | plain _ _ s _ => exact List.Pairwise.imp (fun v e => v.1 e.1) s
  | marked _ _ s _ h =>
    exact List.pairwise_cons.mpr ⟨fun a m e => h a m e.2,List.Pairwise.imp (fun v e => v.1 e.1) s⟩

theorem sibling_bound {flag} (h : Shape (i+1) flag p) (f : Fits S (i+1) p) :
    (kids p).length ≤ cards S.length i := by
  have uniq : ((kids p).map (rep S i)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (sibling_classes h)
    intro a b m n e eq
    have v := rep_same (f.2 a m)
    rw [eq] at v
    exact e (v.trans (rep_same (f.2 b n)).symm)
  have sub : (kids p).map (rep S i) ⊆ codes S i := by
    intro b m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact rep_mem _ _ _
  have g := nodup_le uniq sub
  rwa [List.length_map,count_codes] at g
end IK.Diagram
