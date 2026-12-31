import IK.ExactPaths
import IK.AllWords
/-! An activated machine determines an increment, uniformly on
all live copies of each completed sample in its intuitionistic cone. -/
namespace IK.Exact
open F Select Round P Binary
variable {n r : Nat} {N : Model (F A)} {x y : N.W} {i : Nat}

theorem Node.activation (p : Node n N x r) (m : var N x .machine) (s : ¬var N x .escape) :
    ∃ y, N.le x y ∧ var N y .active ∧ ¬var N y .escape := by
  have t := (p.runs.2.1 x (N.refl _) m).2.1
  apply fail_imp (M:=N) (a:=atom (atom A.active)) (b:=atom (atom A.escape))
  exact fun h => s (t x (N.refl _) h)

theorem Node.sample (p : Node n N x r) (m : var N x .machine) (s : ¬var N x .escape)
    (a : var N x .active) (i j : Nat) (t : j ≤ n) :
    ∃ y, N.le x y ∧ sat n N y (L j) ∧ ¬sat n N y (cost n j) ∧
      Bits (strip N) y Flag.m j i := by
  induction j with
  | zero => exact ⟨x,N.refl _,a,s,by intro k hk; omega⟩
  | succ j ih =>
    obtain ⟨y,e,b,c,d⟩ := ih (by omega)
    have z := every.mp (every.mp (p.runs.2.2.1 x (N.refl _) m).2 j
      (List.mem_range.mpr (by omega))) (i.testBit j) (has _)
    have v := z y e b
    have u : ¬sat n N y (arr (both (L (j+1)) (Mbit j (i.testBit j))) (cost n (j+1))) :=
      fun h => c (v y (N.refl _) h)
    obtain ⟨w,l,⟨b',c'⟩,d'⟩ := fail_imp (M:=N)
      (a:=sharp ((both (L (j+1)) (Mbit j (i.testBit j))).emit n))
      (b:=sharp ((cost n (j+1)).emit n)) u
    exact ⟨w,N.trans e l,b',d',prefix_next d (fun _ _ _ => N.mono l) c'⟩

structure Complete (n : Nat) (N : Model (F A)) (x : N.W) (i : Nat) : Prop where
  full : var N x (.bit .full)
  bits : Bits (strip N) x Flag.m n i

theorem Node.outgoing (p : Node n N x r) (hn : 0 < n) (m : var N x .machine)
    (s : ¬var N x .escape) (a : var N x .active) (i : Nat) :
    ∃ y, N.le x y ∧ Complete n N y i ∧ ¬var N y .endOut := by
  obtain ⟨y,e,b,c,d⟩ := p.sample m s a i n (by omega)
  rw [cost,if_neg (by omega),if_pos rfl] at c
  exact ⟨y,e,⟨(p.runs.2.2.1 x (N.refl _) m).1 y e b,d⟩,c⟩

def reports (n : Nat) (N : Model (F A)) (x : N.W) (i) (b : Pair) :=
  ∀ y, N.le x y → Complete n N y i →
    (¬var N y .endIn ∨ ¬var N y .endOut) → var N y (.val b)

theorem Node.read (p : Node n N x r) (m : var N x .machine) {h : Bool}
    (a : var N x (.phase h)) (l : Trace n N x y) (d : var N y (.mark h (n-1)))
    (g : Bits (strip N) y Flag.g n i) {b c} (z : var N y (.showPair b c)) (ok : Binary.ok b c) (k : Bool)
    {j} (t : ∀ (v : N.W), Bits (strip N) v Flag.g n i → Bits (strip N) v Flag.m n j →
      (strip N).sat (if k then nextTest n else eqTest n) v) :
    reports n N x j (if k then c else b) := by
  intro u e q w
  obtain ⟨v,f,pass,back⟩ := l u e
  have atV := t v (fun j hj => N.mono f (g j hj))
    (fun j hj => pass (.m j _) hj (q.bits j hj))
  have read := back _ (read_mem n h b c k ok) (Or.inl ⟨N.mono f d,N.mono f z,atV⟩)
  have cond := every.mp p.runs.2.2.2.2.2.2 h (has h) u e ⟨N.mono e m,N.mono e a,q.full⟩
  have rules := every.mp (every.mp cond b (contains _)) c (contains _)
  rw [if_pos ((ok_iff ..).mpr ok)] at rules
  have rule := every.mp rules k (has _)
  have out := rule u (N.refl _) read
  exact w.elim (fun neg => out.1.resolve_left neg) (fun neg => out.2.resolve_left neg)

theorem Node.labels (p : Node n N x r) (hn : 0 < n) (hr : n ≤ r) (m : var N x .machine)
    (s : ¬var N x .escape) (i : Nat) :
    ∃ b c, Good n i b c ∧ reports n N x i b ∧ (i+1 < 2^n → reports n N x (i+1) c) := by
  have ph : ∃ h, var N x (.phase h) := by
    rcases (p.runs.2.1 x (N.refl _) m).1.1 with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨h,a⟩ := ph
  obtain ⟨y,py,l,d,g⟩ := p.branch m s a i (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hn] at g
  obtain ⟨b,c,z,w⟩ := py.terminal hn d g
  exact ⟨b,c,z,p.read m a l d g w z.1 false (fun _ => eq_true), fun e =>
    p.read m a l d g w z.1 true (fun _ => succ_true hn e)⟩

theorem Node.agree (p : Node n N x r) (m : var N x .machine) (q : Complete n N x i)
    (s : ¬var N x .endOut) {b c} (u : var N x (.val b)) (v : var N x (.val c)) :
    b = c := by
  have f := (p.runs.2.2.2.1 x (N.refl _) ⟨m,q.full⟩).2.1
  have t := every.mp (every.mp f b (contains _)) c (contains _)
  apply Classical.byContradiction; intro e
  rw [if_neg e] at t
  exact s (t x (N.refl _) ⟨u,v⟩).2

def Count (n : Nat) (N : Model (F A)) (x : N.W) (j : Nat) :=
  j+1 < 2^(2^n) ∧ ∀ i, i < 2^n → reports n N x i (pairAt j (j+1) i)

theorem Node.increment (p : Node n N x r) (hn : 0 < n) (hr : n ≤ r) (m : var N x .machine)
    (s : ¬var N x .escape) (a : var N x .active) : ∃ j, Count n N x j := by
  have b := p.labels hn hr m s
  let f (i) := Classical.choose (b i)
  have z (i) := Classical.choose_spec (b i)
  let g (i) := Classical.choose (z i)
  have h (i) : Good n i (f i) (g i) ∧ reports n N x i (f i) ∧
      (i+1 < 2^n → reports n N x (i+1) (g i)) := Classical.choose_spec (z i)
  have link (i) (hi : i+1 < 2^n) : g i = f (i+1) := by
    obtain ⟨y,e,q,w⟩ := p.outgoing hn m s a (i+1)
    exact (p.later e).agree (N.mono e m) q w ((h i).2.2 hi _ e q (.inr w))
      ((h (i+1)).2.1 _ e q (.inr w))
  obtain ⟨j,hj,bj⟩ := Double.put_bits (fun i => (f i).1) (2^n)
  obtain ⟨k,hk,bk⟩ := Double.put_bits (fun i => (f i).2) (2^n)
  have eq (i) (t : i < 2^n) : pairAt j k i = f i := Prod.ext (bj i t) (bk i t)
  have l := one_lt hn
  have succ : k = j+1 := by
    apply (Binary.increment (show 0 < 2^n by omega) hj hk).mp
    refine ⟨?_,?_,?_⟩
    · rw [eq _ (by omega)]; exact (h 0).1.2.1 rfl
    · intro i hi
      rw [eq i (by omega),eq _ hi,←link i hi]; exact (h i).1.1
    · rw [eq _ (by omega)]; exact (h _).1.2.2 rfl
  subst k
  refine ⟨j,hk,fun i hi => ?_⟩
  rw [eq i hi]; exact (h i).2.1

theorem Node.next (p : Node n N x (r+1)) (m : var N x .machine)
    (s : ¬var N x .escape) (a : var N x .active) :
    ∃ y, N.R x y ∧ var N y .machine ∧ ¬var N y .escape := by
  have t := (p.runs.2.1 x (N.refl _) m).2.2 x (N.refl _) a
  obtain ⟨y,e,q⟩ := p.seek (alive n) t.1
  exact ⟨y,e,q.1,fun h => s (t.2.1 x (N.refl _) (p.lift e (escape n) (.inl ⟨q.1,h⟩)))⟩

theorem Node.link (p : Node n N x (r+1)) (hn : 0 < n) (m : var N x .machine)
    (s : ¬var N x .escape) (a : var N x .active) (e : N.R x y) (m' : var N y .machine)
    {j k} (cj : Count n N x j) (ck : Count n N y k) : k = j+1 := by
  apply bit_eq (n:=2^n) (Nat.lt_of_succ_lt ck.1) cj.1
  intro i hi
  obtain ⟨u,l,q,w⟩ := p.outgoing hn m s a i
  obtain ⟨v,f,d⟩ := N.forth e l
  have pu := p.later l
  have mv := N.mono d m'
  have act := (pu.runs.2.2.2.1 u (N.refl _) ⟨N.mono l m,q.full⟩).2.2 u (N.refl _)
    (N.mono l a)
  have wi : ¬var N v .endIn := fun b =>
    w (act.1 u (N.refl _) (pu.lift f (incoming n) (.inl ⟨mv,b⟩)))
  have cv : Complete n N v i := ⟨pu.flag f (a:=.full) trivial q.full,
    fun j hj => pu.flag f (a:=.m j _) hj (q.bits j hj)⟩
  have b := cj.2 i hi u l q (.inr w)
  have c := ck.2 i hi v d cv (.inl wi)
  have t := every.mp (every.mp act.2 (pairAt j (j+1) i) (contains _))
    (pairAt k (k+1) i) (contains _)
  apply Eq.symm; apply Classical.byContradiction; intro bad
  rw [if_neg (show (pairAt j (j+1) i).2 ≠ (pairAt k (k+1) i).1 from bad)] at t
  exact w (t u (N.refl _) ⟨b,pu.lift f (letter_mem _ _) (.inl ⟨mv,c⟩)⟩)

end IK.Exact
