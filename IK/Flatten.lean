import IK.Rounds
/-! Preservation of every modal test at depth two (§10). -/
namespace IK.Round
open F
variable {α : Type}

def star : F α → F (F α)
 | .atom p => atom (atom p)
 | .bot => bot
 | .conj a b => conj (star a) (star b)
 | .disj a b => disj (star a) (star b)
 | .impl a b => impl (star a) (star b)
 | .box a => box (atom (box a))
 | .dia a => dia (atom (dia a))

def equation : F α → F (F α)
 | .box a => iffF (atom (box a)) (star a)
 | .dia a => iffF (atom (dia a)) (star a)
 | _ => top

def H (S : List (F α)) := meet (S.map equation)
def update (S : List (F α)) := box (H S) :: S.map star
def flatten (S : List (F α)) (a : F α) := impl (box (H S)) (star a)

theorem star_md (a : F α) : (star a).md ≤ 1 := by
  induction a <;> simp [star,md,Nat.max_le, *]
theorem flatten_md (S : List (F α)) (a : F α) : (flatten S a).md ≤ 2 := by
  have hh : (H S).md ≤ 1 := by
    apply meet_depth
    intro b m
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
    cases c <;> simp [equation,md,top,iffF,star_md]
  simp only [flatten,md]
  have := star_md a
  omega

def old (N : Model (F (F α))) : Model (F α) :=
  {N with V := fun p => N.V (star p),mono := fun l => N.mono l}

theorem old_truth (N : Model (F (F α))) (a : F α) (x : N.W) :
    N.sat (sharp (star a)) x ↔ (old N).sat (sharp a) x := by
  induction a generalizing x with
  | atom _ | box _ | dia _ | bot => exact Iff.rfl
  | conj a b i j => exact and_congr (i x) (j x)
  | disj a b i j => exact or_congr (i x) (j x)
  | impl a b i j => exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i y) (j y))

def expandValue : F (F α) → F (F α)
 | .atom (.atom p) => atom (atom p)
 | .atom (.box a) | .atom (.dia a) => sharp a
 | .box (.atom (.box a)) => atom (box a)
 | .dia (.atom (.dia a)) => atom (dia a)
 | _ => top
def expand (M : Model (F α)) : Model (F (F α)) :=
  { M with V := fun p => M.sat (expandValue p), mono := fun l => M.persist _ l }

theorem expand_truth (M : Model (F α)) (a : F α) (x : M.W) :
    (expand M).sat (sharp (star a)) x ↔ M.sat (sharp a) x := by
  induction a generalizing x with
  | atom _ | box _ | dia _ | bot => exact Iff.rfl
  | conj a b i j => exact and_congr (i x) (j x)
  | disj a b i j => exact or_congr (i x) (j x)
  | impl a b i j => exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i y) (j y))

theorem sharp_meet (N : Model (F α)) (l : List (F α)) (x : N.W) :
    N.sat (sharp (meet l)) x ↔ ∀ a ∈ l, N.sat (sharp a) x := by
  induction l with
  | nil => exact iff_of_true N.always (by simp)
  | cons a l ih => simp only [meet,sharp,Model.sat,ih,List.forall_mem_cons]

theorem expand_H (M : Model (F α)) (S : List (F α)) (x : M.W) :
    (expand M).sat (sharp (H S)) x := by
  apply (sharp_meet ..).mpr
  intro u m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  cases a with
  | box a | dia a => exact ⟨fun y _ => (expand_truth M a y).mpr,
      fun y _ => (expand_truth M a y).mp⟩
  | _ => exact (expand M).always

theorem expand_z (M : Model (F α)) (S : List (F α)) (x : M.W) :
    (expand M).V (box (H S)) x := by
  unfold H
  cases S <;> exact M.always

theorem expand_rule (M : Model (F α)) (a : F α) (x : M.W)
    (e : M.sat (rule true a) x) : (expand M).sat (rule true (star a)) x := by
  cases a with
  | box a | dia a => exact e
  | _ => exact (expand M).always

theorem expand_delta (M : Model (F α)) (S : List (F α)) (x : M.W)
    (e : M.sat (delta true S) x) : (expand M).sat (delta true (update S)) x := by
  apply (meet_sat ..).mpr
  intro u m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  rcases List.mem_cons.mp t with rfl | k
  · exact ⟨⟨fun _ _ _ _ _ z _ => expand_H M S z,fun y _ _ => expand_z M S y⟩,
      fun _ _ _ _ _ z _ => expand_z M S z⟩
  · obtain ⟨a,c,rfl⟩ := List.mem_map.mp k
    exact expand_rule M a x (delta_get e c)

theorem expand_theta (M : Model (F α)) (S : List (F α)) (x : M.W)
    (r : Nat) (e : M.sat (theta (delta true S) r) x) :
    (expand M).sat (theta (delta true (update S)) r) x := by
  induction r generalizing x with
  | zero => exact (expand M).always
  | succ r ih => exact ⟨expand_delta M S x e.1,fun u l v p => ih v (e.2 u l v p)⟩

theorem read_equation (N : Model (F (F α))) (S : List (F α)) (x : N.W)
    (h : N.sat (sharp (H S)) x) (a : F α) (m : a ∈ S) :
    N.sat (sharp (equation a)) x :=
  (sharp_meet ..).mp h _ (List.mem_map.mpr ⟨a,m,rfl⟩)

theorem old_rule (N : Model (F (F α))) (S : List (F α)) (x : N.W)
    (a : F α) (m : a ∈ S) (e : N.sat (rule true (star a)) x)
    (h : N.sat (box (sharp (H S))) x) : (old N).sat (rule true a) x := by
  cases a with
  | box a =>
    have u (y) (l : N.le x y) (z) (r : N.R y z) :
        N.V (atom (box a)) z ↔ (old N).sat (sharp a) z := by
      have g := read_equation N S z (h y l z r) (box a) m
      exact (N.eq_at (a:=atom (atom (box a))) (b:=sharp (star a)) g).trans (old_truth N a z)
    refine ⟨⟨?_,?_⟩,e.2⟩
    · exact fun y l p v s z r => (u v (N.trans l s) z r).mp (e.1.1 y l p v s z r)
    · exact fun y l p => e.1.2 y l (fun v s z r => (u v (N.trans l s) z r).mpr (p v s z r))
  | dia a =>
    have u (y) (l : N.le x y) (z) (r : N.R y z) :
        N.V (atom (dia a)) z ↔ (old N).sat (sharp a) z := by
      have g := read_equation N S z (h y l z r) (dia a) m
      exact (N.eq_at (a:=atom (atom (dia a))) (b:=sharp (star a)) g).trans (old_truth N a z)
    refine ⟨⟨?_,?_⟩,e.2⟩
    · intro y l p
      obtain ⟨z,r,s⟩ := e.1.1 y l p
      exact ⟨z,r,(u y l z r).mp s⟩
    · rintro y l ⟨z,r,p⟩
      exact e.1.2 y l ⟨z,r,(u y l z r).mpr p⟩
  | _ => exact (old N).always

theorem old_theta (N : Model (F (F α))) (S : List (F α)) (x : N.W)
    (r : Nat) (e : N.sat (theta (delta true (update S)) r) x)
    (z : N.V (box (H S)) x) : (old N).sat (theta (delta true S) r) x := by
  induction r generalizing x with
  | zero => exact (old N).always
  | succ r ih =>
    have d : N.sat (delta true (update S)) x := e.1
    have g := delta_get d (a:=box (H S)) (by simp [update])
    constructor
    · apply (meet_sat ..).mpr
      intro u m
      obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
      exact old_rule N S x a k
        (delta_get d (List.mem_cons_of_mem _ (List.mem_map_of_mem k))) (g.1.1 x (N.refl _) z)
    · exact fun u l v p => ih v (e.2 u l v p) (g.2 x (N.refl _) z u l v p)

/-- The depth-two translation preserves every budget, including zero. -/
theorem flatten_all (S : List (F α)) (a : F α) (r : Nat) :
    Succeeds true S a r ↔ Succeeds true (update S) (flatten S a) r := by
  constructor
  · intro h N _ _ w _ g x l z
    have t := old_theta N S x r (N.persist _ l g) z
    exact (old_truth N a x).mpr (h (old N) trivial x x (N.refl _) t)
  · intro h M _ _ x _ g
    exact (expand_truth M a x).mp (h (expand M) trivial x x (M.refl _)
      (expand_theta M S x r g) x (M.refl _) (expand_z M S x))
end IK.Round
