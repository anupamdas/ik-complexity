import IK.IndexedEncode

/-!
The binary choices in the forest generator are ordinary instructions.
Bound the height of a run until its continuation by induction on the
*total* node budget. Children and later roots consume disjoint shares
of that budget. Label construction scans a list of table addresses
for every address prepended to the label.
-/
namespace IK.Indexed
open IndexedZero Profiles

def genCost (n b : Nat) := b * (n * (n+2) + 5 + b) + 1

/-- The additive height charge is polynomial in the table size and node budget. -/
theorem genCost_poly {f g : Nat → Nat} (u : Resource.Polynomial f) (v : Resource.Polynomial g) :
    Resource.Polynomial (fun n => genCost (f n) (g n)) :=
  (v.mul (((u.mul (u.add (.const 2))).add (.const 5)).add v)).add (.const 1)

private theorem gen_split {n b i j : Nat} (e : i + j = b) :
    genCost n i + genCost n j ≤ genCost n b + 1 := by
  subst b
  let k := n * (n+2) + 5
  have p := Nat.mul_le_mul_left i (show k+i ≤ k+(i+j) by omega)
  have q := Nat.mul_le_mul_left j (show k+j ≤ k+(i+j) by omega)
  unfold genCost
  rw [Nat.add_mul]
  dsimp only [k] at p q
  omega

private theorem gen_succ (n b : Nat) :
    genCost n b + 3 + b + 1 + n*(n+2) + 1 + 1 ≤ genCost n (b+1) := by
  let k := n*(n+2)+5
  have e : (b+1) * (k+(b+1)) = b*(k+b)+b+(k+(b+1)) := by
    rw [Nat.succ_mul, ← Nat.add_assoc k b, Nat.mul_succ]
  dsimp only [k] at e
  unfold genCost
  omega

variable {α : Type} [DecidableEq α] {S : List (F α)} {a : F α}
  {t : Ticket} {c : Kont} {r b h n i j : Nat} {z : List (F α)}

/-- Read a single arbitrary address by a binary scan over the remaining rows. -/
private theorem pickAny {src : List (F α)} {Q : F α → Prop}
    (hyp : ∀ x ∈ src, Checks (step (input S a))
      (.label t c r b n ((x::z).map (idx S))) h (Q x)) :
    Checks (step (input S a)) (.pick t c r b n (z.map (idx S)) (src.map (idx S)))
      (h + src.length + 1) (∃ x ∈ src, Q x) := by
  induction src with
  | nil => exact Checks.stop (a:=false) rfl (by simp)
  | cons x u ih =>
    have left := hyp x List.mem_cons_self
    have right := ih (fun y m => hyp y (List.mem_cons_of_mem _ m))
    have len : h + (x::u).length + 1 = h + u.length + 1 + 1 := by simp [Nat.add_assoc]
    rw [len]
    refine Checks.iff ?_ (Checks.either rfl
      (Checks.mono (show h ≤ h + u.length + 1 by omega) left) right)
    simp [or_and_right,exists_or]

/-- At most n more addresses may be prepended to z. Repetitions are legal. -/
private theorem labelAny {Q : List (F α) → Prop}
    (hyp : ∀ l, l ⊆ S → l.length ≤ n → Checks (step (input S a))
      (.divide t c r 0 b ((l ++ z).map (idx S))) h (Q (l ++ z))) :
    Checks (step (input S a)) (.label t c r b n (z.map (idx S)))
      (h + n*(S.length+2) + 1) (∃ l, l ⊆ S ∧ l.length ≤ n ∧ Q (l ++ z)) := by
  induction n generalizing z with
  | zero =>
    have base := hyp [] (by simp) (by simp)
    rw [Nat.zero_mul, Nat.add_zero]
    refine Checks.iff ?_ (Checks.go rfl base)
    constructor
    · exact fun q => ⟨[],by simp,by simp,q⟩
    · rintro ⟨l,_,u,q⟩
      have e : l = [] := by simpa using u
      exact e ▸ q
  | succ n ih =>
    have base := hyp [] (by simp) (by simp)
    have choose : ∀ x ∈ S, Checks (step (input S a))
        (.label t c r b n ((x::z).map (idx S))) (h + n*(S.length+2) + 1)
        (∃ l, l ⊆ S ∧ l.length ≤ n ∧ Q (l ++ (x::z))) := by
      intro x m
      apply ih
      intro l u v
      have g : l ++ [x] ⊆ S := List.append_subset.mpr ⟨u,by simpa⟩
      simpa using hyp (l ++ [x]) g (by simpa using v)
    have pick := pickAny (Q := fun x => ∃ l, l ⊆ S ∧ l.length ≤ n ∧ Q (l ++ (x::z))) choose
    have len : h + (n+1)*(S.length+2) + 1 =
        h + n*(S.length+2) + 1 + S.length + 1 + 1 := by rw [Nat.succ_mul]; omega
    rw [len]
    refine Checks.iff ?_ (Checks.either rfl
      (Checks.mono (show h ≤ h + n*(S.length+2) + 1 + S.length + 1 by omega) base) pick)
    constructor
    · rintro (q|⟨x,m,l,u,v,q⟩)
      · exact ⟨[],by simp,by simp,q⟩
      · exact ⟨l ++ [x],List.append_subset.mpr ⟨u,by simpa⟩,by simpa using v,by simpa using q⟩
    · rintro ⟨l,u,v,q⟩
      rcases List.eq_nil_or_concat l with rfl|⟨l,x,rfl⟩
      · exact .inl q
      · rw [List.concat_eq_append] at u v q
        obtain ⟨w,m⟩ := List.append_subset.mp u
        exact .inr ⟨x,by simpa using m,l,w,by simpa using v,by simpa using q⟩

/-- Each continuation receives exactly the share left after the children. -/
private theorem divideAny {L : Ids} {Q : Nat → Nat → Prop}
    (hyp : ∀ x y, x + y = i+j → i ≤ x → Checks (step (input S a))
      (.forest t (.descend r y L c) r x) h (Q x y)) :
    Checks (step (input S a)) (.divide t c (r+1) i j L) (h+j+1)
      (∃ x y, x+y = i+j ∧ i ≤ x ∧ Q x y) := by
  induction j generalizing i with
  | zero =>
    refine Checks.iff ?_ (Checks.go rfl (hyp i 0 rfl (Nat.le_refl _)))
    constructor
    · exact fun q => ⟨i,0,rfl,Nat.le_refl _,q⟩
    · rintro ⟨x,y,u,v,q⟩
      rwa [show x = i by omega, show y = 0 by omega] at q
  | succ j ih =>
    have here := hyp i (j+1) rfl (Nat.le_refl _)
    have later := ih (i:=i+1) (fun x y u v => hyp x y (by omega) (by omega))
    rw [← Nat.add_assoc h j 1]
    refine Checks.iff ?_ (Checks.either rfl
      (Checks.mono (show h ≤ h+j+1 by omega) here) later)
    constructor
    · rintro (q|⟨x,y,u,v,q⟩)
      · exact ⟨i,j+1,rfl,Nat.le_refl _,q⟩
      · exact ⟨x,y,by omega,by omega,q⟩
    · rintro ⟨x,y,u,v,q⟩
      by_cases m : x = i
      · left; rwa [m, show y = j+1 by omega] at q
      · exact .inr ⟨x,y,by omega,by omega,q⟩


private def GenAt (S : List (F α)) (a : F α) (b : Nat) : Prop :=
  ∀ {t : Ticket} {c : Kont} {r h : Nat} {P : Forest α → Prop},
    (∀ l, Fits S r b l → Checks (step (input S a)) (.yield t c (packF S l)) h (P l)) →
    Checks (step (input S a)) (.forest t c r b)
      (h + genCost S.length b) (∃ l, Fits S r b l ∧ P l)

variable {P : Forest α → Prop}

/-- Having built the first tree, generate its siblings, then prepend it. -/
private theorem siblingsAny {p : Code α} (g : GenAt S a j)
    (hyp : ∀ l, Fits S r j l →
      Checks (step (input S a)) (.yield t c (packF S (p::l))) h (P (p::l))) :
    Checks (step (input S a)) (.forest t (.siblings (enc S p) c) r j)
      (h+1+genCost S.length j) (∃ l, Fits S r j l ∧ P (p::l)) := by
  apply g (P:=fun l => P (p::l))
  intro l f
  exact Checks.go rfl (hyp l f)

private def First (S : List (F α)) (r b : Nat) (P : Forest α → Prop) (L : List (F α)) :=
  ∃ cs tl, Fits S r (b+1) (.node L cs :: tl) ∧ P (.node L cs :: tl)

/-- Run the child generator, resume the sibling generator, and account for
the two returns. The sum of both recursive height bounds suffices. -/
private theorem divided {L : List (F α)}
    (rec : ∀ x, x ≤ b → GenAt S a x)
    (hyp : ∀ l, Fits S r (b+1) l →
      Checks (step (input S a)) (.yield t c (packF S l)) h (P l))
    (ok : L ⊆ S) (len : L.length ≤ S.length) :
    Checks (step (input S a)) (.divide t c r 0 b (L.map (idx S)))
      (h+genCost S.length b+3+b+1) (First S r b P L) := by
  cases r with
  | zero =>
    have child := siblingsAny (p:=.node L []) (P:=P) (r:=0)
      (rec b (Nat.le_refl _)) (fun l f => hyp _ (.leaf ok len f))
    rw [enc] at child
    refine Checks.iff ?_ (Checks.go rfl
      (Checks.mono (show h+1+genCost S.length b ≤ h+genCost S.length b+3+b by omega) child))
    constructor
    · rintro ⟨l,f,q⟩
      exact ⟨[],l,.leaf ok len f,q⟩
    · rintro ⟨cs,l,f,q⟩
      cases f with
      | leaf _ _ e => exact ⟨l,e,q⟩
  | succ r =>
    let Q := fun i j => ∃ cs, Fits S r i cs ∧
        ∃ l, Fits S (r+1) j l ∧ P (.node L cs :: l)
    refine Checks.iff ?_ (divideAny (Q:=Q) ?_)
    · constructor
      · rintro ⟨i,j,e,_,cs,g,l,f,q⟩
        exact ⟨cs,l,.cons ok len (by omega) g f,q⟩
      · rintro ⟨cs,l,f,q⟩
        cases f with
        | cons _ _ e g u => exact ⟨_,_,by omega,Nat.zero_le _,cs,g,l,u,q⟩
    · intro i j e _
      have eq : i+j = b := by omega
      have u := gen_split (n:=S.length) eq
      refine Checks.mono (show h+1+genCost S.length j+1+genCost S.length i ≤
        h+genCost S.length b+3 by omega) ?_
      apply rec i (by omega)
        (P:=fun cs => ∃ l, Fits S (r+1) j l ∧ P (.node L cs :: l))
      intro cs f
      have siblings := siblingsAny (p:=.node L cs) (P:=P) (r:=r+1)
        (rec j (by omega)) (fun l g => hyp _ (.cons ok len eq f g))
      rw [enc] at siblings
      exact Checks.go rfl siblings

private theorem genAt_all (S : List (F α)) (a : F α) (b : Nat) : GenAt S a b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro t c r h P hyp
    cases b with
    | zero =>
      have cost : h+genCost S.length 0 = h+1 := by simp [genCost]
      rw [cost]
      refine Checks.iff ?_ (Checks.go rfl (hyp [] .nil))
      constructor
      · exact fun q => ⟨[],.nil,q⟩
      · rintro ⟨l,f,q⟩
        cases f
        exact q
    | succ b =>
      have now := hyp [] .nil
      have rest := labelAny (z:=[]) (Q:=First S r b P) (n:=S.length)
        (h:=h+genCost S.length b+3+b+1)
        (S:=S) (a:=a) (t:=t) (c:=c) (r:=r) (b:=b) (fun l u v => by
          simpa using divided (L:=l) (fun i e => ih i (by omega)) hyp u v)
      have bound := gen_succ S.length b
      refine Checks.mono (show h+genCost S.length b+3+b+1+S.length*(S.length+2)+1+1 ≤
        h+genCost S.length (b+1) by omega) ?_
      have e : (input S a).ms.size = S.length := (IndexedZero.size a S).1
      refine Checks.iff ?_ (Checks.either (by simp [step,build,e])
        (Checks.mono (show h ≤ h+genCost S.length b+3+b+1+S.length*(S.length+2)+1 by omega) now) rest)
      simp only [List.append_nil,First]
      constructor
      · rintro (q|⟨L,_,_,cs,l,f,q⟩)
        · exact ⟨[],.nil,q⟩
        · exact ⟨_,f,q⟩
      · rintro ⟨l,f,q⟩
        cases f with
        | nil => exact .inl q
        | leaf u v m => exact .inr ⟨_,u,v,_,_,.leaf u v m,q⟩
        | cons u v d g m => exact .inr ⟨_,u,v,_,_,.cons u v d g m,q⟩

/-- All and only forests within the depth and total size bounds are
generated. The continuation may perform an arbitrary checked computation. -/
theorem generate (hyp : ∀ l, Fits S r b l →
    Checks (step (input S a)) (.yield t c (packF S l)) h (P l)) :
    Checks (step (input S a)) (.forest t c r b)
      (h+genCost S.length b) (∃ l, Fits S r b l ∧ P l) :=
  genAt_all S a b hyp

end IK.Indexed

