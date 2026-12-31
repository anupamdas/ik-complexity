import IK.Profiles
namespace IK.Profiles
open F
variable {α : Type} {S : List (F α)} {M : Model α} {d : Nat}

theorem lePath_length {l t} (h : lePath S M l t) : l.length = t.length := by
  induction l generalizing t <;> cases t <;> simp only [lePath,List.length_cons] at *
  all_goals first | rfl | contradiction | exact congrArg Nat.succ (by solve_by_elim [And.right])

theorem raise {k x} {s : World S M d} (p : Path S M d k x s.val)
    {t : World S M d} (l : (quotient S M d).le s t) {a} (ha : a ∈ S) (hx : M.sat a x) :
    ∃ y, Path S M d k y t.val ∧ M.sat a y := by
  obtain ⟨j,y,q⟩ := t.property
  have eq : k = j := by
    have := p.len
    have := q.len
    have := lePath_length l
    omega
  subst j
  have h := head_sim l
  rw [p.head,q.head] at h
  exact ⟨y,q,(label_iff S M ha k y).mp (h.labels ((label_iff S M ha k x).mpr hx))⟩

theorem down {k x} {s t : World S M d} (p : Path S M d (k+1) x s.val)
    (e : (quotient S M d).R s t) :
    ∃ y, M.R x y ∧ Path S M d k y t.val := by
  obtain ⟨c,h,a⟩ := e
  rw [p.head] at h
  obtain ⟨y,r,rfl⟩ := (child_iff _ _ _ _ _).mp h
  exact ⟨y,r,by rw [a]; exact .step p r⟩

noncomputable def child {k x y} {s : World S M d} (p : Path S M d (k+1) x s.val)
    (r : M.R x y) : World S M d := ⟨_,k,y,.step p r⟩
theorem child_edge {k x y} {s : World S M d} (p : Path S M d (k+1) x s.val)
    (r : M.R x y) : (quotient S M d).R s (child p r) :=
  ⟨_,by rw [p.head]; exact (child_iff _ _ _ _ _).mpr ⟨_,r,rfl⟩,rfl⟩

/-- Truth lemma at *every* representative of a realised history. -/
theorem truth (a : F α) (ha : a.subs ⊆ S) {k x} {s : World S M d}
    (p : Path S M d k x s.val) (hk : a.md ≤ k) :
    (quotient S M d).sat a s ↔ M.sat a x := by
  have mem := ha (mem_subs a)
  induction a generalizing k x s with
  | atom b =>
    change atom b ∈ lab (hd s.val) ↔ _
    rw [p.head]
    exact label_iff S M mem k x
  | bot => exact Iff.rfl
  | conj a b ia ib | disj a b ia ib | impl a b ia ib =>
    simp only [md] at hk
    have ma : a.subs ⊆ S := by intro c m; apply ha; simp [subs,m]
    have mb : b.subs ⊆ S := by intro c m; apply ha; simp [subs,m]
    have ka : a.md ≤ k := by omega
    have kb : b.md ≤ k := by omega
    have i {k x} {s : World S M d} (p : Path S M d k x s.val) (hk : a.md ≤ k) := ia ma (s:=s) p hk (ma (mem_subs _))
    have j {k x} {s : World S M d} (p : Path S M d k x s.val) (hk : b.md ≤ k) := ib mb (s:=s) p hk (mb (mem_subs _))
    first
    | exact and_congr (i (s:=s) p ka) (j (s:=s) p kb)
    | exact or_congr (i (s:=s) p ka) (j (s:=s) p kb)
    | constructor
      · intro h y l e
        obtain ⟨u,q,t⟩ := p.lift l
        let v : World S M d := ⟨u,k,y,q⟩
        exact (j (s:=v) q kb).mp (h v t ((i (s:=v) q ka).mpr e))
      · intro h u l e
        obtain ⟨y,q,f⟩ := raise p l mem h
        exact (j (s:=u) q kb).mpr (f _ (M.refl y) ((i (s:=u) q ka).mp e))
  | box a ia | dia a ia =>
    cases k with
    | zero => simp [md] at hk
    | succ k =>
      have ma : a.subs ⊆ S := by intro c m; apply ha; simp [subs,m]
      have ka : a.md ≤ k := Nat.le_of_succ_le_succ hk
      have i {k x} {s : World S M d} (p : Path S M d k x s.val) (hk : a.md ≤ k) := ia ma (s:=s) p hk (ma (mem_subs _))
      first
      | constructor
        · intro h y l z r
          obtain ⟨u,q,t⟩ := p.lift l
          let v : World S M d := ⟨u,k+1,y,q⟩
          have b : Path S M d (k+1) y v.val := q
          exact (i (s:=child (s:=v) b r) (.step q r) ka).mp (h v t _ (child_edge (s:=v) b r))
        · intro h u l v r
          obtain ⟨y,q,f⟩ := raise p l mem h
          obtain ⟨z,e,c⟩ := down q r
          exact (i (s:=v) c ka).mpr (f _ (M.refl y) z e)
      | constructor
        · rintro ⟨t,r,h⟩
          obtain ⟨y,e,q⟩ := down p r
          exact ⟨y,e,(i (s:=t) q ka).mp h⟩
        · rintro ⟨y,e,h⟩
          exact ⟨child p e,child_edge p e,(i (s:=child p e) (.step p e) ka).mpr h⟩

def runs (n : Nat) : Nat → Nat
 | 0 => cards n 0
 | i+1 => (runs n i + 1) * cards n (i+1)

theorem cards_le_runs (n d : Nat) : cards n d ≤ runs n d := by
  cases d with
  | zero => exact Nat.le_refl _
  | succ i => rw [runs,Nat.succ_mul]; omega

/-- The extra cost of remembering the whole history is absorbed by
three additional bits in the bottom argument of the tower. -/
theorem runs_bound (n d : Nat) :
    2 * runs n d + n + 2 ≤ tower (n+3) (d+1) := by
  induction d with
  | zero =>
    simp only [runs,cards,tower,Nat.pow_add]
    have := Nat.lt_two_pow_self (n:=n)
    omega
  | succ d ih =>
    have h := cards_le_runs n d
    have low : n + 1 ≤ runs n (d+1) := by
      apply Nat.le_trans _ (cards_le_runs n _)
      rw [cards]
      have := Nat.lt_two_pow_self (n:=n+cards n d)
      omega
    apply Nat.le_trans (show 2 * runs n (d+1) + n + 2 ≤ 4 * runs n (d+1) by omega)
    rw [runs,cards,tower]
    calc
      _ ≤ 4 * (2^runs n d * 2^(n+cards n d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
      _ = 2^(2 + (runs n d + (n+cards n d))) := by
        rw [← Nat.pow_add, Nat.pow_add 2 2]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

def paths (S : List (F α)) : Nat → List (List (Code α))
 | 0 => (codes S 0).map (fun c => [c])
 | i+1 => cross (fun l a => l ++ [a]) ([] :: paths S i) (codes S (i+1))

theorem count_paths (S : List (F α)) (d : Nat) :
    (paths S d).length = runs S.length d := by
  induction d <;> simp [runs,paths,cross_length,count_codes, *]

def extras (S : List (F α)) : Nat → List (List (Code α))
 | 0 => [[]]
 | k+1 => [] :: paths S k

theorem add_path {k c l} (e : l ∈ extras S k) (m : c ∈ codes S k) :
    l ++ [c] ∈ paths S k := by
  cases k with
  | zero =>
    simp [extras] at e
    subst l
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  | succ k => exact cross_mem (fun l a => l ++ [a]) e m

theorem Path.prepend {k x t} (p : Path S M d k x t) {l} (e : l ∈ extras S k) :
    l ++ t ∈ paths S d := by
  induction p generalizing l with
  | root => exact add_path e (profile_mem _ _ _ _)
  | step p r ih =>
    rw [← List.singleton_append,← List.append_assoc]
    exact ih (List.mem_cons_of_mem _ (add_path e (profile_mem _ _ _ _)))

def Covered (M : Model α) (bound : Nat) : Prop :=
  ∃ l : List M.W, l.length ≤ bound ∧ ∀ x, x ∈ l

theorem cover_quotient (S : List (F α)) (M : Model α) (d : Nat) :
    Covered (quotient S M d) (runs S.length d) := by
  classical
  let ok := fun l => ∃ k x, Path S M d k x l
  let good := (paths S d).filter fun l => decide (ok l)
  have hg (l) (m : l ∈ good) : ok l := of_decide_eq_true (List.mem_filter.mp m).2
  refine ⟨good.attachWith ok hg,?_,?_⟩
  · rw [List.length_attachWith,← count_paths]
    exact List.length_filter_le _ _
  · intro s
    apply (List.mem_attachWith _ _).mpr
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true s.property⟩
    obtain ⟨k,x,p⟩ := s.property
    have e : [] ∈ extras S k := by cases k <;> simp [extras]
    exact p.prepend e

theorem bounded_countermodel {a : F α} (ha : a.subs ⊆ S) (depth : a.md ≤ d)
    (bad : ¬ Valid .k a) :
    ∃ N : Model α, Covered N (runs S.length d) ∧ ∃ x, ¬ N.sat a x := by
  apply Classical.byContradiction
  intro h
  apply bad
  intro N _ x
  let w : World S N d := ⟨_,d,x,.root x⟩
  apply (truth a ha (s:=w) (.root x) depth).mp
  exact Classical.byContradiction fun t => h ⟨_,cover_quotient S N d,w,t⟩

/-- Quantitative finite model property, for any covering subformula table.
In particular one can take a list of the distinct subformulas. -/
theorem finite_model {a : F α} (ha : a.subs ⊆ S) (depth : a.md ≤ d)
    (bad : ¬ Valid .k a) :
    ∃ N : Model α, Covered N (tower (S.length+3) (d+1)) ∧ ∃ x, ¬ N.sat a x := by
  obtain ⟨N,⟨l,h,u⟩,q⟩ := bounded_countermodel ha depth bad
  have := runs_bound S.length d
  exact ⟨N,⟨l,by omega,u⟩,q⟩
end IK.Profiles
