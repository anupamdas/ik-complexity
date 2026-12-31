import IK.Theory
import IK.Binary
/-! Specialisation of §§5–7 at depth one. An IPC template has ordinary
letters and n parameters, each with a literal for each Boolean value.
The selector supplies all 2^n words at a single future of the source. -/
namespace IK.Select
open F IPC
variable {α β : Type} {n : Nat}
inductive Sym (α : Type) (n : Nat) where
  | data : α → Sym α n
  | bit : Fin n → Bool → Sym α n
deriving DecidableEq, Repr
inductive Var (α : Type) where
  | data : α → Var α
  | bit : Nat → Bool → Var α
  | level : Nat → Var α
  | cost : Nat → Var α
deriving DecidableEq, Repr

def emit : Sym α n → Var α
 | .data a => .data a
 | .bit i v => .bit i.val v

def atWord (M : Model α) (w : Nat) (n : Nat) : Model (Sym α n) :=
  { M with
    V := fun p x => match p with
      | .data a => M.V a x
      | .bit i v => w.testBit i.val = v
    mono := by
             intro p x y l
             cases p with
             | data => exact M.mono l
             | bit => exact id }

def base (K : Model (Var α)) := view K Var.data

def dataList : F (Sym α n) → List α
 | .atom (.data a) => [a]
 | .atom (.bit _ _) | .bot => []
 | .conj a b | .disj a b | .impl a b => dataList a ++ dataList b
 | .box a | .dia a => dataList a

def each (l : List β) (f : β → F α) := meet (l.map f)
def someF (l : List β) (f : β → F α) := joinF (l.map f)

theorem each_sat {M : Model α} {x : M.W} {l : List β} {f : β → F α} :
    M.sat (each l f) x ↔ ∀ i ∈ l, M.sat (f i) x := by
  simp [each,meet_sat]

theorem some_sat {M : Model α} {x : M.W} {l : List β} {f : β → F α} :
    M.sat (someF l f) x ↔ ∃ i ∈ l, M.sat (f i) x := by
  rw [someF,join_sat]
  constructor
  · rintro ⟨a,m,t⟩
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
    exact ⟨i,u,t⟩
  · rintro ⟨i,u,t⟩
    exact ⟨_,List.mem_map.mpr ⟨i,u,rfl⟩,t⟩

def copy (a : α) : F (Var α) :=
  conj (impl (atom (.data a)) (box (atom (.data a))))
       (impl (dia (atom (.data a))) (atom (.data a)))

def jump (i : Nat) (v : Bool) : F (Var α) :=
  impl (atom (.level i))
       (impl (impl (conj (atom (.level (i+1))) (atom (.bit i v))) (atom (.cost (i+1))))
             (atom (.cost i)))

def branching (i : Nat) : F (Var α) :=
  conj (jump i false) (conj (jump i true)
    (impl (conj (atom (.bit i false)) (atom (.bit i true))) bot))

def child (a : F (Sym α n)) :=
  conj (atom (.level 0))
    (conj (each (List.range n) branching)
      (impl (atom (.level n)) (disj (atom (.cost n)) (a.rename emit))))

def body (s : α) (a : F (Sym α n)) :=
  conj (each (dataList a) copy)
    (conj (impl (box (atom (.cost 0))) (atom (.data s)))
      (conj (impl (atom (.data s)) (box (atom (.cost n))))
        (box (child a))))

def query (s : α) (a : F (Sym α n)) := impl (body s a) (atom (.data s))

variable {K : Model (Var α)} {x y u : K.W} {w : Nat} {s : α}
def Fixed (K : Model (Var α)) (y : K.W) (n w : Nat) :=
  ∀ z, K.le y z → ∀ i, i < n → ∀ b, K.V (.bit i b) z ↔ w.testBit i = b

theorem Fixed.more (g : Fixed K y n w) (l : K.le y u) :
    Fixed K u n w := fun z e => g z (K.trans l e)

theorem transport (a : F (Sym α n)) (m : a.md = 0)
    (copied : ∀ b ∈ dataList a, K.sat (copy b) x)
    (r : K.R x y) (g : Fixed K y n w) :
    (atWord (base K) w n).sat a x ↔ K.sat (a.rename emit) y := by
  induction a generalizing x y with
  | bot => exact Iff.rfl
  | atom p =>
    cases p with
    | data b =>
      have t := copied b List.mem_cons_self
      exact ⟨fun h => t.1 x (K.refl _) h x (K.refl _) y r,
        fun h => t.2 x (K.refl _) ⟨y,r,h⟩⟩
    | bit i v => exact (g y (K.refl _) i.val i.isLt v).symm
  | box | dia => simp [md] at m
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at m
    have left {u v} (l : K.le x u) (e : K.R u v) (q : K.le y v) :=
      i (by omega) (fun _ t => K.persist _ l (copied _ (List.mem_append.mpr (.inl t))))
        e (g.more q)
    have right {u v} (l : K.le x u) (e : K.R u v) (q : K.le y v) :=
      j (by omega) (fun _ t => K.persist _ l (copied _ (List.mem_append.mpr (.inr t))))
        e (g.more q)
    first
    | exact and_congr (left (K.refl _) r (K.refl _)) (right (K.refl _) r (K.refl _))
    | exact or_congr (left (K.refl _) r (K.refl _)) (right (K.refl _) r (K.refl _))
    | constructor
      · intro h z f c
        obtain ⟨u,e,l⟩ := K.back r f
        exact (right l e f).mp (h u l ((left l e f).mpr c))
      · intro h u l c
        obtain ⟨z,e,f⟩ := K.forth r l
        exact (right l e f).mpr (h z f ((left l e f).mp c))

variable {a : F (Sym α n)}

theorem finish (w : Nat) (c : K.sat (child a) y) (p : ¬K.V (.cost 0) y) :
    ∃ z, K.le y z ∧ ¬K.V (.cost n) z ∧ Fixed K z n w ∧ K.sat (a.rename emit) z := by
  have bi (i) (t : i < n) := each_sat.mp c.2.1 i (List.mem_range.mpr t)
  have gen (k : Nat) (lim : k ≤ n) : ∃ z, K.le y z ∧ ¬K.V (.cost k) z ∧
      K.V (.level k) z ∧ ∀ i, i < k → K.V (.bit i (w.testBit i)) z := by
    induction k with
    | zero => exact ⟨y,K.refl _,p,c.1,by simp⟩
    | succ k ih =>
      obtain ⟨v,l,f,b,d⟩ := ih (by omega)
      have j : K.sat (jump k (w.testBit k)) y := by
        cases w.testBit k
        · exact (bi k lim).1
        · exact (bi k lim).2.1
      have neg := mt (j v l b v (K.refl _)) f
      obtain ⟨z,e,h,q⟩ := fail_imp neg
      refine ⟨z,K.trans l e,q,h.1,?_⟩
      intro i m
      by_cases r : i = k
      · subst i; exact h.2
      · exact K.mono e (d i (by omega))
  obtain ⟨z,l,f,b,d⟩ := gen n (Nat.le_refl _)
  refine ⟨z,l,f,?_,Or.resolve_left (c.2.2 z l b) f⟩
  intro v e i j t
  have k := K.mono e (d i j)
  constructor
  · intro h
    have bad := (bi i j).2.2 v (K.trans l e)
    cases g : w.testBit i <;> rw [g] at k <;> cases t
    · rfl
    · exact False.elim (bad ⟨k,h⟩)
    · exact False.elim (bad ⟨h,k⟩)
    · rfl
  · rintro rfl; exact k

theorem select (m : a.md = 0) (b : K.sat (body s a) x) (q : ¬K.V (.data s) x) (w : Nat) :
    ∃ u, K.le x u ∧ ¬K.V (.data s) u ∧ (atWord (base K) w n).sat a u := by
  obtain ⟨v,y,l,r,h⟩ := fail_box (mt (b.2.1 x (K.refl _)) q)
  obtain ⟨z,e,f,g,t⟩ := finish w (b.2.2.2 v l y r) h
  obtain ⟨u,j,k⟩ := K.back r e
  have xu := K.trans l k
  have cop := each_sat.mp b.1
  exact ⟨u,xu,fun h => f (b.2.2.1 u xu h u (K.refl _) z j),
    (transport a m (fun _ u => K.persist _ xu (cop _ u)) j g).mpr t⟩

theorem gather (m : a.md = 0) (b : K.sat (body s a) x) (q : ¬K.V (.data s) x)
    (l : List Nat) : ∃ u, K.le x u ∧ ¬K.V (.data s) u ∧
      ∀ w ∈ l, (atWord (base K) w n).sat a u := by
  induction l with
  | nil => exact ⟨x,K.refl _,q,by simp⟩
  | cons w l ih =>
    obtain ⟨v,k,f,h⟩ := ih
    obtain ⟨u,e,g,t⟩ := select m (K.persist _ k b) f w
    refine ⟨u,K.trans k e,g,?_⟩
    intro i r
    rcases List.mem_cons.mp r with rfl|r
    · exact t
    · exact (atWord (base K) i n).persist a e (h i r)

theorem expand (m : a.md = 0) (bad : ¬K.sat (query s a) x) :
    ∃ u, K.le x u ∧ ¬(base K).V s u ∧ ∀ w, w < 2^n → (atWord (base K) w n).sat a u := by
  obtain ⟨v,e,h,k⟩ := fail_imp bad
  obtain ⟨u,l,f,t⟩ := gather m h k (List.range (2^n))
  exact ⟨u,K.trans e l,f,fun _ b => t _ (List.mem_range.mpr b)⟩
end IK.Select
