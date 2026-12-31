import IK.Shallow
/-! Modal unrolling Θ in §10. The link to the IPC interpolants E
is a separate theorem. We work directly with the finite modal test. -/
namespace IK.Round
open F
variable {α : Type}

def sharp : F α → F (F α)
 | .atom p => atom (atom p)
 | .bot => bot
 | .conj a b => conj (sharp a) (sharp b)
 | .disj a b => disj (sharp a) (sharp b)
 | .impl a b => impl (sharp a) (sharp b)
 | .box a => atom (box a)
 | .dia a => atom (dia a)

def rule (propagate : Bool) : F α → F (F α)
 | .box a =>
   let p := atom (box a)
   conj (iffF p (box (sharp a))) (if propagate then impl p (box p) else top)
 | .dia a =>
   let p := atom (dia a)
   conj (iffF p (dia (sharp a))) (if propagate then impl (dia p) p else top)
 | _ => top

def delta (b : Bool) (S : List (F α)) := meet (S.map (rule b))
def theta (q : F α) : Nat → F α
 | 0 => top
 | r+1 => conj q (box (theta q r))

def test (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :=
  impl (theta (delta b S) r) (sharp a)
def Succeeds (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :=
  Valid .k (test b S a r)

@[simp] theorem md_sharp (a : F α) : (sharp a).md = 0 := by
  induction a <;> simp [sharp,md, *]
theorem delta_depth (b : Bool) (S : List (F α)) : (delta b S).md ≤ 1 := by
  apply meet_depth
  intro u m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  cases a <;> cases b <;> simp [rule,md,top,iffF]

theorem test_depth (b : Bool) (S : List (F α)) (a : F α) (r : Nat) :
    (test b S a r).md ≤ r := by
  suffices (theta (delta b S) r).md ≤ r by simpa [test,md]
  induction r with
  | zero => simp [theta,md,top]
  | succ r ih =>
    rw [theta,md,md]
    have := delta_depth b S
    omega

theorem sharp_truth (M : Model α) (a : F α) (x : M.W) :
    (genuine M).sat (sharp a) x ↔ M.sat a x := by
  induction a generalizing x with
  | atom _ | bot | box _ | dia _ => exact Iff.rfl
  | conj a b i j => exact and_congr (i x) (j x)
  | disj a b i j => exact or_congr (i x) (j x)
  | impl a b i j => exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i y) (j y))

theorem genuine_rule (M : Model α) (b : Bool) (t : b = true → M.Tr) (a : F α) (x : M.W) :
    (genuine M).sat (rule b a) x := by
  cases a with
  | box a =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact fun _ _ f _ l z r => (sharp_truth M a z).mpr (f _ l z r)
    · exact fun _ _ f _ l z r => (sharp_truth M a z).mp (f _ l z r)
    · cases b with
      | false => exact (genuine M).always
      | true =>
        intro y _ f z l u r
        exact M.box_pass (t rfl) r a (M.persist (.box a) l f)
  | dia a =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro y l ⟨z,r,h⟩
      exact ⟨z,r,(sharp_truth M a z).mpr h⟩
    · rintro y l ⟨z,r,h⟩
      exact ⟨z,r,(sharp_truth M a z).mp h⟩
    · cases b with
      | false => exact (genuine M).always
      | true =>
        rintro y l ⟨z,r,h⟩
        exact M.dia_pass (t rfl) r a h
  | _ => exact (genuine M).always

theorem genuine_theta (M : Model α) (b : Bool) (t : b = true → M.Tr)
    (S : List (F α)) (r : Nat) (x : M.W) :
    (genuine M).sat (theta (delta b S) r) x := by
  induction r generalizing x with
  | zero => exact (genuine M).always
  | succ r ih =>
    refine ⟨(meet_sat _ _ _).mpr ?_,fun _ _ z _ => ih z⟩
    intro u m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact genuine_rule M b t a x

theorem sound {b : Bool} {S : List (F α)} {a : F α} {r : Nat}
    (h : Succeeds b S a r) : Valid (if b then .k4 else .k) a := by
  intro M f x
  have t : b = true → M.Tr := by rintro rfl; exact f
  exact (sharp_truth M a x).mp (h (genuine M) trivial x x (M.refl x)
    (genuine_theta M b t S r x))

theorem delta_get {b : Bool} {S : List (F α)} {a : F α} {N : Model (F α)} {x : N.W}
    (e : N.sat (delta b S) x) (ha : a ∈ S) : N.sat (rule b a) x :=
  (meet_sat N _ x).mp e _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

theorem accurate {b : Bool} {S : List (F α)} (a : F α) (ha : a.subs ⊆ S)
    (N : Model (F α)) (r : Nat) (x : N.W) (e : N.sat (theta (delta b S) r) x)
    (h : a.md ≤ r) : N.sat (sharp a) x ↔ (strip N).sat a x := by
  induction a generalizing r x with
  | atom _ | bot => exact Iff.rfl
  | conj a c ia ic | disj a c ia ic | impl a c ia ic =>
    simp only [md,Nat.max_le] at h
    have u := ia (by intro k m; apply ha; simp [subs,m]) r
    have v := ic (by intro k m; apply ha; simp [subs,m]) r
    first
    | exact and_congr (u x e h.1) (v x e h.2)
    | exact or_congr (u x e h.1) (v x e h.2)
    | exact forall_congr' fun y => forall_congr' fun l =>
        imp_congr (u y (N.persist _ l e) h.1) (v y (N.persist _ l e) h.2)
  | box a ia | dia a ia =>
    cases r with
    | zero => simp [md] at h
    | succ r =>
      have u := ia (by intro k m; apply ha; simp [subs,m]) r
      have ha' := ha (mem_subs _)
      have ruleAt := delta_get (b:=b) (N:=N) (x:=x) e.1 ha'
      have k : a.md ≤ r := Nat.le_of_succ_le_succ h
      first
      | apply (N.eq_at (a:=atom (box a)) (b:=box (sharp a)) ruleAt.1).trans
        exact forall_congr' fun y => forall_congr' fun l => forall_congr' fun z =>
          forall_congr' fun s => u z (e.2 y l z s) k
      | apply (N.eq_at (a:=atom (dia a)) (b:=dia (sharp a)) ruleAt.1).trans
        constructor
        · rintro ⟨y,s,p⟩
          exact ⟨y,s,(u y (e.2 x (N.refl _) y s) k).mp p⟩
        · rintro ⟨y,s,p⟩
          exact ⟨y,s,(u y (e.2 x (N.refl _) y s) k).mpr p⟩

theorem enough {a : F α} {S : List (F α)} {r : Nat} (b : Bool)
    (ha : a.subs ⊆ S) (d : a.md ≤ r) (v : Valid .k a) : Succeeds b S a r := by
  intro N _ _ x _ e
  exact (accurate a ha N r x e d).mpr (v (strip N) trivial x)

theorem cutoff {a : F α} {S : List (F α)} {r : Nat}
    (ha : a.subs ⊆ S) (d : a.md ≤ r) : Succeeds false S a r ↔ Valid .k a :=
  ⟨sound,enough false ha d⟩

theorem guarded_round {a : F α} {r : Nat} (d : a.md ≤ r) :
    Succeeds true (guard 0 a).subs (guard 0 a) r ↔ Valid .k a := by
  constructor
  · exact fun t => (level_guards .k4 a).mpr (sound t)
  · exact fun v => enough true (fun _ z => z) (by rwa [guard_md]) ((level_guards .k a).mp v)

theorem trim (M : Model α) (a : F α) (x : M.W) (r : Nat) :
    M.sat (theta a (r+1)) x → M.sat (theta a r) x := by
  induction r generalizing x with
  | zero => exact fun _ => M.always
  | succ r ih => exact fun h => ⟨h.1,fun u l v s => ih v (h.2 u l v s)⟩

theorem monotone {b : Bool} {S : List (F α)} {a : F α} {r : Nat}
    (h : Succeeds b S a r) : Succeeds b S a (r+1) :=
  fun N _ w x l e => h N trivial w x l (trim N _ x r e)
end IK.Round
