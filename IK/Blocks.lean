import IK.Routes
/-! Class-local search in Proposition 3.4. A list guesses the final
marked set in the current class. Only strict extensions cost a recursive
call. The theorem bounds the two resources separately. -/
namespace IK.Diagram
open Profiles Classical
variable {α : Type} {S : List (F α)} {p q a b : Code α} {i d k : Nat}
  {l r s t : List (Code α)} {A B : Fam α}

abbrev atRoot (p : Code α) : Fam α := fun a => a = p

theorem Same.labels (e : Same i p q) {a} : a ∈ lab p ↔ a ∈ lab q := by
  cases i with
  | zero => exact ⟨fun h => e.1 h,fun h => e.2 h⟩
  | succ => exact ⟨fun h => e.1.1 h,fun h => e.2.1 h⟩

theorem root_up (o : Occ d (atRoot p) i s) (v : Occ d (atRoot q) i t) (u : Up i s t) :
    Dom d p q := by
  induction o generalizing t with
  | @root a m =>
    have e : a = p := m
    subst a
    cases t with
    | nil => contradiction
    | cons b r =>
      have hr : r = [] := by cases r <;> first | rfl | exact False.elim u.2
      subst r
      cases v with
      | root eq => have h : b = q := eq; subst b; exact u.1
      | down z _ => exact False.elim (nonempty_occ z rfl)
  | @down j l c h m ih =>
    cases t with
    | nil => contradiction
    | cons b r =>
      have hr : r ≠ [] := by
        rintro rfl
        cases l with
        | nil => exact nonempty_occ h rfl
        | cons => exact u.2
      exact ih (parent v hr) u.2

theorem iso_occ (e : Iso d p q) (o : Occ d (atRoot p) i s) (g : B q) :
    ∃ t, Occ d B i t ∧ Up i s t ∧ Iso i (hd s) (hd t) := by
  induction o with
  | @root a m =>
    have h : a = p := m
    subst a
    exact ⟨[q],.root g,⟨e.same.1,trivial⟩,e⟩
  | down _ m ih =>
    obtain ⟨t,h,v,w⟩ := ih
    obtain ⟨a,n,r⟩ := w.2.1 _ m
    exact ⟨a::t,.down h n,⟨Iso.same r |>.1,v⟩,r⟩

theorem send_request (o : Occ d (atRoot p) i s)
    (lift : ∀ q, A q → Dom d p q → ∃ q', B q' ∧ Iso d q q')
    {a} (bound : a.md ≤ i) (h : Request d A i s a) : Request d B i s a := by
  have move {t} (v : Occ d A i t) (u : Up i s t) :
      ∃ l, Occ d B i l ∧ Up i s l ∧ Iso i (hd t) (hd l) := by
    obtain ⟨q,g,z⟩ := single v
    obtain ⟨b,w,e⟩ := lift q g (root_up o z u)
    obtain ⟨l,m,t',f⟩ := iso_occ e z w
    exact ⟨l,m,up_trans u t',f⟩
  cases a with
  | impl a b =>
    intro n
    obtain ⟨t,w,z,u,v⟩ := h n
    obtain ⟨l,m,f,r⟩ := move w z
    exact ⟨l,m,f,r.same.labels.mp u,mt r.same.labels.mpr v⟩
  | box a =>
    intro n
    obtain ⟨t,w,z,c,u,v⟩ := h n
    obtain ⟨l,m,f,r⟩ := move w z
    cases i with
    | zero => simp [F.md] at bound
    | succ i =>
      obtain ⟨b,e,j⟩ := r.2.1 c u
      exact ⟨l,m,f,b,e,mt (Iso.same j).labels.mpr v⟩
  | _ => trivial

def Good (S : List (F α)) (d : Nat) (p : Code α) :=
  Fits S d p ∧ Shape d true p

theorem class_bound (g : ∀ q ∈ l, Good S d q ∧ Same d p q)
    (h : l.Pairwise fun a b => ¬Iso d a b) :
    l.length ≤ slots S.length d := by
  have e (a) (m : a ∈ l) (b) (n : b ∈ l) := (g a m).2.symm.trans (g b n).2
  rw [← slot_length]
  exact route_count (fun a m => (g a m).1.1) (fun a m => (g a m).1.2) e h

theorem cover_class (g : ∀ q, A q → Good S d q) (m : A p) :
    ∃ l : List (Code α), p ∈ l ∧ l.length ≤ slots S.length d ∧
      (∀ q ∈ l, A q ∧ Same d p q) ∧ (∀ q, A q → Same d p q → ∃ a ∈ l, Iso d q a) := by
  suffices ∀ (k : Nat) (t : List (Code α)), slots S.length d ≤ t.length + k →
      p ∈ t → (∀ q ∈ t, A q ∧ Same d p q) → (t.Pairwise fun a b => ¬Iso d a b) →
      ∃ l : List (Code α), p ∈ l ∧ l.length ≤ slots S.length d ∧
        (∀ q ∈ l, A q ∧ Same d p q) ∧ (∀ q, A q → Same d p q → ∃ a ∈ l, Iso d q a) by
    exact this (slots S.length d) [p] (by omega) List.mem_cons_self
      (by intro q u; obtain rfl := List.mem_singleton.mp u; exact ⟨m,dom_self ..,dom_self ..⟩)
      (by simp)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t sz pt gt dt
    by_cases v : ∃ q, A q ∧ Same d p q ∧ ∀ b ∈ t, ¬Iso d q b
    · obtain ⟨q,aq,sq,nq⟩ := v
      have gu : ∀ b ∈ q::t, A b ∧ Same d p b := by
        intro b u
        rcases List.mem_cons.mp u with rfl|u
        · exact ⟨aq,sq⟩
        · exact gt b u
      have du := List.pairwise_cons.mpr ⟨nq,dt⟩
      have hl := class_bound (fun b u => ⟨g b (gu b u).1,(gu b u).2⟩) du
      simp only [List.length_cons] at hl
      exact ih (k-1) (by omega) (q::t) (by simp only [List.length_cons]; omega)
        (List.mem_cons_of_mem _ pt) gu du
    · refine ⟨t,pt,class_bound (fun b u => ⟨g b (gt b u).1,(gt b u).2⟩) dt,gt,?_⟩
      intro q aq sq
      exact byContradiction fun h => v ⟨q,aq,sq,fun b e i => h ⟨b,e,i⟩⟩

def Above (d : Nat) (p q : Code α) := Dom d p q ∧ ¬Dom d q p

def Block (S : List (F α)) (d : Nat) : Nat → Fam α
 | 0, _ => False
 | k+1, p => ∃ l : List (Code α), p ∈ l ∧ l.length ≤ slots S.length d ∧
     ∀ q ∈ l, Good S d q ∧ Same d p q ∧
       passes S d (fun b => b ∈ l ∨ (Above d p b ∧ Block S d k b)) q

theorem Block.closed (S : List (F α)) (d : Nat) :
    Closed S d (fun q => ∃ k, Block S d k q) := by
  intro i s o a m t
  obtain ⟨p,⟨_|k,e⟩,u⟩ := single o
  · contradiction
  obtain ⟨l,h,sz,v⟩ := e
  have inside (q) (n : q ∈ l) : Block S d (k+1) q := by
    refine ⟨l,n,sz,?_⟩
    intro b j
    obtain ⟨gb,sb,f⟩ := v b j
    refine ⟨gb,(v q n).2.1.symm.trans sb,?_⟩
    intro r w y c z d'
    obtain ⟨loc,req⟩ := f r w y c z d'
    refine ⟨loc,req_mono ?_ req⟩
    rintro a' (n'|⟨⟨e1,e2⟩,j'⟩)
    · exact .inl n'
    · have eq := (v q n).2.1
      exact .inr ⟨⟨dom_trans eq.2 e1,fun u' => e2 (dom_trans u' eq.2)⟩,j'⟩
  obtain ⟨loc,req⟩ := (v p h).2.2 i s u a m t
  refine ⟨loc,req_mono ?_ req⟩
  rintro q (n|⟨_,z⟩)
  · exact ⟨_,inside q n⟩
  · exact ⟨k,z⟩

theorem iso_self (i : Nat) (p : Code α) : Iso i p p := by
  induction i generalizing p with
  | zero => exact ⟨dom_self ..,dom_self ..⟩
  | succ i ih =>
    exact ⟨⟨dom_self ..,dom_self ..⟩,fun a m => ⟨a,m,ih a⟩,fun a m => ⟨a,m,ih a⟩⟩

theorem Block.complete (h : Closed S d A) (good : ∀ a, A a → Good S d a) (m : A p)
    (fuel : heightCap S.length d < weight S d p + k) : Block S d k p := by
  induction k generalizing p with
  | zero => have := weight_le S d p; omega
  | succ k ih =>
    obtain ⟨l,u,c,g,cov⟩ := cover_class good m
    refine ⟨l,u,c,?_⟩
    intro q z
    obtain ⟨n,e⟩ := g q z
    refine ⟨good q n,e,?_⟩
    intro i s o a ma t
    obtain ⟨loc,req⟩ := h (occ_mono (B:=A) (by rintro _ rfl; exact n) o) a ma t
    refine ⟨loc,send_request o ?_ t req⟩
    intro b y qb
    have pb := dom_trans e.1 qb
    by_cases bp : Dom d b p
    · obtain ⟨x,v,j⟩ := cov b y ⟨pb,bp⟩
      exact ⟨x,.inl v,j⟩
    · have lt := weight_lt (good p m).1 (good b y).1 pb bp
      exact ⟨b,.inr ⟨⟨pb,bp⟩,ih y (by omega)⟩,iso_self ..⟩

/-- Class recursion with explicit bounds on the list length and nesting.
The quantifiers are semantic, without a claim about a machine encoding. -/
theorem blocks (a : F α) (ha : a.subs ⊆ S) (cl : Stock S) (k : a.md ≤ d) :
    (¬Valid .k a) ↔ ∃ p, Block S d (heightCap S.length d + 1) p ∧ a ∉ lab p := by
  constructor
  · intro non
    apply byContradiction
    intro no
    apply non
    intro N _ x
    let A := realised S N d
    have g : Closed S d (small d A) := prune_closed (realised_closed N d cl)
    have j : ∀ p, small d A p → Good S d p := by
      rintro q ⟨shape,p,⟨y,rfl⟩,fold⟩
      exact ⟨(fits_code (profile_mem S N d y)).fold fold,shape⟩
    obtain ⟨q,f,v⟩ := prune_plain d (profile S N d x)
    have b := Block.complete (p:=q) (k:=heightCap S.length d + 1) g j
      ⟨mark v,_,⟨x,rfl⟩,f⟩ (by omega)
    apply (label_iff S N (ha (F.mem_subs _)) d x).mp
    rw [f.label]
    exact byContradiction fun e => no ⟨q,b,e⟩
  · rintro ⟨p,h,e⟩ v
    exact e ((truth (Block.closed S d) a ha (.root ⟨_,h⟩) k).mp (v (world d _) trivial _))
end IK.Diagram
