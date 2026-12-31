import IK.ArenaSound
/-! Serialize an actual finite block in a complete n-ary grid.
Root indices are 0,...,n-1. Missing children are left inactive.
The locator is used to prove existence, never in the verifier. -/
namespace IK.Arena
open F Resource Resource.Input Resource.Stack Resource.Scan Diagram Profiles Classical
variable {w s t : Word} {n i j l d k r x y : Nat} {a b : Formula}
  {p q c : Code Nat} {u v : List (Code Nat)} {A B : Fam Nat}

def locate (n : Nat) (u : List (Code Nat)) (x : Nat) : Option (Code Nat) :=
  if n = 0 ∨ x < n then u[x]? else
    (locate n u (x/n-1)).bind fun p => (kids p)[x%n]?
termination_by x
decreasing_by have := Nat.div_le_self x n; omega

theorem locate_top (u : List (Code Nat)) (h : x < n) :
    locate n u x = u[x]? := by rw [locate,if_pos (.inr h)]

theorem locate_node (h : locate n u x = some p) (e : j < n) :
    locate n u (node n x j) = (kids p)[j]? := by
  have t : n ≤ node n x j := by rw [node,Nat.succ_mul]; omega
  have z : node n x j / n = x+1 := by
    rw [node,Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt e,Nat.add_zero]
  have v : node n x j % n = j := by
    rw [node,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt e]
  rw [locate,if_neg (by omega),z,v,Nat.add_sub_cancel,h]
  rfl

def payload (w : Word) (n : Nat) (u : List (Code Nat)) (x i : Nat) :=
  ∃ p, locate n u x = some p ∧ (i = n ∨ ∃ a : Formula, Matrix.At w i a ∧ a ∈ lab p)

def signal (w : Word) (n d : Nat) (u : List (Code Nat)) (z : Nat) :=
  ∃ x, x < cap n d ∧ ∃ i, i ≤ n ∧ x*(n+1)+i = z ∧ payload w n u x i

noncomputable def pack (w : Word) (n d : Nat) (u : List (Code Nat)) : Word :=
  (List.range (width n d)).map fun z => decide (signal w n d u z)

theorem pack_size (w : Word) (n d : Nat) (u : List (Code Nat)) :
    (pack w n d u).length = width n d := by simp [pack]

theorem pack_at (w : Word) (u : List (Code Nat)) (h : x < cap n d) (v : i ≤ n) :
    Matrix.bit (pack w n d u) (x*(n+1)+i) ↔ payload w n u x i := by
  have t : x*(n+1)+i < (List.range (width n d)).length := by
    have q := Nat.mul_le_mul_right (n+1) (show x+1 ≤ cap n d from h)
    rw [Nat.succ_mul] at q
    rw [List.length_range,width]
    omega
  simp only [Matrix.bit,pack,List.getElem?_map,List.getElem?_eq_getElem t,List.getElem_range]
  change some (decide (signal w n d u (x*(n+1)+i))) = some true ↔ _
  rw [Option.some.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨y,_,j,e,q,p⟩
    obtain ⟨rfl,rfl⟩ := Matrix.stride (n:=n+1) (by omega : j < n+1) (by omega : i < n+1) q
    exact p
  · exact fun p => ⟨x,h,i,v,rfl,p⟩

theorem pack_active (w : Word) (u : List (Code Nat)) (h : x < cap n d) :
    active n (pack w n d u) x ↔ ∃ p, locate n u x = some p := by
  refine (pack_at w u h (Nat.le_refl n)).trans ?_
  exact ⟨fun ⟨p,g,_⟩ => ⟨p,g⟩,fun ⟨p,g⟩ => ⟨p,g,.inl rfl⟩⟩

theorem pack_mark (h : x < cap n d) (v : w.length ≤ n)
    (m : locate n u x = some p) (a' : Matrix.At w i a) :
    mark n (pack w n d u) x i ↔ a ∈ lab p := by
  have z := Nat.lt_of_lt_of_le a'.lt v
  refine (pack_at w u h (Nat.le_of_lt z)).trans ?_
  constructor
  · rintro ⟨q,g,l|⟨b,t,f⟩⟩
    · omega
    · obtain rfl := Option.some.inj (m.symm.trans g)
      rwa [a'.unique t]
  · exact fun g => ⟨p,m,.inr ⟨a,a',g⟩⟩

theorem good_below (h : Good (stock w) (r+1) p) (g : c ∈ kids p) :
    Good (stock w) r c := by
  refine ⟨h.1.2 _ g,?_⟩
  cases h.2 with
  | plain _ _ _ all => exact Diagram.mark (all _ g)
  | marked _ b _ all _ =>
    rcases List.mem_cons.mp g with rfl|e
    · exact b
    · exact Diagram.mark (all _ e)

theorem pack_real (h : Pad w n d) (t : l+r = d) (v : x < cap n l)
    (m : locate n u x = some p) (g : Good (stock w) r p) :
    Real w n (pack w n d u) r x p := by
  induction r generalizing l x p with
  | _ =>
    have v' := Nat.lt_of_lt_of_le v (cap_mono (by omega : l ≤ d) n)
    have z : Names w n (pack w n d u) x p :=
      ⟨g.1.label,fun a => pack_mark v' (Nat.le_trans (Nat.le_add_right _ _) h.room) m a⟩
    first
    | exact z
    | rename_i r ih
      have slot (j) (b : j < n) := Nat.lt_of_lt_of_le (node_lt v b)
        (cap_mono (by omega : l+1 ≤ d) n)
      refine ⟨z,?_,?_⟩
      · intro j b a
        obtain ⟨c,e⟩ := (pack_active w u (slot j b)).mp a
        have k := e
        rw [locate_node m b] at k
        have y := List.mem_of_getElem? k
        exact ⟨c,y,ih (l:=l+1) (by omega) (node_lt v b) e (good_below g y)⟩
      · intro c k
        obtain ⟨j,b,e⟩ := List.getElem_of_mem k
        have v0 := Nat.le_trans (sibling_bound g.2 g.1) (h.siblings (by omega))
        have v1 : j < n := Nat.lt_of_lt_of_le b v0
        have f : locate n u (node n x j) = some c := by
          rw [locate_node m v1,List.getElem?_eq_getElem b,e]
        exact ⟨j,v1,(pack_active w u (slot j v1)).mpr ⟨_,f⟩,
          ih (l:=l+1) (by omega) (node_lt v v1) f (good_below g k)⟩

theorem bundle (h : Pad w n d) (b : u.length ≤ n) (g : ∀ p ∈ u, Good (stock w) d p) :
    Bundle w n d (pack w n d u) (contains u) := by
  constructor
  · intro x e
    have z : x < n := e.1
    obtain ⟨p,f⟩ := (pack_active w u (Nat.lt_of_lt_of_le z (cap_ge _ _))).mp e.2
    have m : p ∈ u := List.mem_of_getElem? ((locate_top u z).symm.trans f)
    exact ⟨p,m,pack_real h (Nat.zero_add _) z f (g p m)⟩
  · intro p m
    obtain ⟨x,v,q⟩ := List.getElem_of_mem m
    have y := Nat.lt_of_lt_of_le v b
    have f : locate n u x = some p := by rw [locate_top u y,List.getElem?_eq_getElem v,q]
    exact ⟨x,⟨y,(pack_active w u (Nat.lt_of_lt_of_le y (cap_ge _ _))).mpr ⟨_,f⟩⟩,
      pack_real h (Nat.zero_add _) y f (g p m)⟩

end IK.Arena
