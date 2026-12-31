import IK.ExactTests
/-! Paid paths. The trace invariant transports every completed sample
up a checker path and transports the requested readout back down. -/
namespace IK.Exact
open F Select Round P
variable {n r : Nat} {N : Model (F A)} {x y z : N.W}

abbrev var (N : Model (F A)) (x : N.W) (p : A) := N.V (atom p) x
abbrev named (n) (N : Model (F A)) (x : N.W) (d) := N.V (dia (arg n d)) x
structure Node (n) (N : Model (F A)) (x : N.W) (r) : Prop where
  paid : N.sat (theta (delta true (psi n).subs) r) x
  runs : sat n N x (program n)
  again : N.V (box (G n)) x

theorem Node.later (p : Node n N x r) (e : N.le x y) : Node n N y r :=
  ⟨N.persist _ e p.paid,N.persist _ e p.runs,N.mono e p.again⟩

theorem Node.descend (p : Node n N x (r+1)) (e : N.R x y) : Node n N y r := by
  have t := delta_get p.paid.1 (global n)
  exact ⟨p.paid.2 x (N.refl _) y e, t.1.1 x (N.refl _) p.again x (N.refl _) y e,
    t.2 x (N.refl _) p.again x (N.refl _) y e⟩

theorem Node.flag (p : Node n N x (r+1)) (e : N.R x y) {a} (h : bounded n a)
    (u : var N x (.bit a)) : var N y (.bit a) := by
  have b : sat n N x (expose a) := by
    cases a with
    | full => exact p.runs.1.1
    | m i v => exact (every.mp (every.mp p.runs.1.2 i (List.mem_range.mpr h)).1 v (has v)).1
    | g i v => exact (every.mp (every.mp p.runs.1.2 i (List.mem_range.mpr h)).1 v (has v)).2
  exact (delta_get p.paid.1 (flag_mem h)).1.1 x (N.refl _)
    (b x (N.refl _) u) x (N.refl _) y e

theorem Node.seek (p : Node n N x (r+1)) {d} (s : stated n d) (u : named n N x d) :
    ∃ y, N.R x y ∧ (strip N).sat (arg n d) y := by
  obtain ⟨y,e,h⟩ := (delta_get p.paid.1 s).1.1 x (N.refl _) u
  exact ⟨y,e,(sharp_arg ..).mp h⟩

theorem Node.lift (p : Node n N x (r+1)) (e : N.R x y) {d} (s : stated n d)
    (u : (strip N).sat (arg n d) y ∨ named n N y d) : named n N x d := by
  have t := delta_get p.paid.1 s
  rcases u with h|h
  · exact t.1.2 x (N.refl _) ⟨y,e,(sharp_arg ..).mpr h⟩
  · exact t.2 x (N.refl _) ⟨y,e,h⟩

def Trace (n : Nat) (N : Model (F A)) (x y : N.W) :=
  ∀ u, N.le x u → ∃ v, N.le y v ∧
    (∀ a, bounded n a → var N u (.bit a) → var N v (.bit a)) ∧
    (∀ d, stated n d → ((strip N).sat (arg n d) v ∨ named n N v d) → named n N u d)

theorem Node.trace (p : Node n N x (r+1)) (e : N.R x y) : Trace n N x y := by
  intro u l
  obtain ⟨v,a,b⟩ := N.forth e l
  exact ⟨v,b,fun _ => (p.later l).flag a,fun _ => (p.later l).lift a⟩
theorem Trace.join (p : Trace n N x y) (q : Trace n N y z) : Trace n N x z := by
  intro u l
  obtain ⟨v,e,a,b⟩ := p u l
  obtain ⟨w,f,c,d⟩ := q v e
  exact ⟨w,f,fun i h s => c i h (a i h s),fun i h s => b i h (.inr (d i h s))⟩

theorem prefix_next {f : Nat → Bool → Flag} {j i}
    (b : Bits (strip N) x f j i) (e : ∀ k v, k < j → var N x (.bit (f k v)) →
    var N y (.bit (f k v))) (t : var N y (.bit (f j (i.testBit j)))) :
    Bits (strip N) y f (j+1) i := by
  intro k hk
  by_cases a : k = j
  · subst k; exact t
  · exact e k _ (by omega) (b k (by omega))

theorem Node.branch (p : Node n N x r) (m : var N x .machine) (s : ¬var N x .escape)
    {h} (b : var N x (.phase h)) (i j : Nat) (t : j < n) (q : j < r) :
    ∃ y, Node n N y (r-(j+1)) ∧ Trace n N x y ∧ var N y (.mark h j) ∧
      Bits (strip N) y Flag.g (j+1) i := by
  induction j with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      have a := (every.mp p.runs.2.2.2.2.1 h (has h)).1 x (N.refl _) ⟨m,b⟩
      rcases a with a|a
      · exact (s a).elim
      obtain ⟨y,e,u,v⟩ := p.seek (choice_mem h (i.testBit 0) t)
        (every.mp a _ (has _))
      refine ⟨y,p.descend e,p.trace e,u,?_⟩
      intro k hk
      rw [show k = 0 by omega]; exact v
  | succ j ih =>
    obtain ⟨y,py,l,a,c⟩ := ih (by omega) (by omega)
    rw [show r-(j+1) = r-(j+2)+1 by omega] at py
    have d := every.mp (every.mp py.runs.2.2.2.2.1 h (has h)).2 j
      (List.mem_range.mpr (by omega))
    obtain ⟨z,e,u,v⟩ := py.seek (choice_mem h (i.testBit (j+1)) t)
      (every.mp (d y (N.refl _) a) _ (has _))
    exact ⟨z,py.descend e,l.join (py.trace e),u,
      prefix_next c (fun k _ hk => py.flag e (a:=.g k _) (show k < n by omega)) v⟩

theorem pairs_sat {f : Pair → Bool} (u : sat n N x (pairs f)) :
    ∃ b c, Binary.ok b c ∧ f b = true ∧ var N x (.showPair b c) := by
  obtain ⟨b,_,h⟩ := P.some.mp u
  obtain ⟨c,_,h⟩ := P.some.mp h
  split at h
  · rename_i e; obtain ⟨v,w⟩ := Bool.and_eq_true _ _ |>.mp e
    exact ⟨b,c,(ok_iff ..).mp v,w,h⟩
  · exact False.elim h

theorem one_lt (h : 0 < n) : 1 < 2^n :=
  Nat.lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) h)

def Good (n i : Nat) (b c : Pair) :=
  Binary.ok b c ∧ (i = 0 → Binary.lead b) ∧ (i = 2^n-1 → Binary.ends b)

theorem Node.terminal (p : Node n N x r) (hn : 0 < n) {h i}
    (m : var N x (.mark h (n-1))) (g : Bits (strip N) x Flag.g n i) :
    ∃ b c, Good n i b c ∧ var N x (.showPair b c) := by
  have a := every.mp p.runs.2.2.2.2.2.1 h (has h) x (N.refl _) m
  have l := one_lt hn
  by_cases t : i = 0
  · subst i
    have z : sat n N x (solid n false) := by
      apply every.mpr; intro j q
      have u := g j (List.mem_range.mp q); rw [Nat.zero_testBit] at u; exact u
    obtain ⟨b,c,k,v,w⟩ := pairs_sat (a.2.1 x (N.refl _) z)
    exact ⟨b,c,⟨k,fun _ => (start_iff _).mp v, by omega⟩,w⟩
  by_cases u : i = 2^n-1
  · subst i
    have z : sat n N x (solid n true) := by
      apply every.mpr; intro j q
      have f := g j (List.mem_range.mp q)
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true (List.mem_range.mp q)] at f; exact f
    obtain ⟨b,c,k,v,w⟩ := pairs_sat (a.2.2 x (N.refl _) z)
    exact ⟨b,c,⟨k,by omega,fun _ => (end_iff _).mp v⟩,w⟩
  obtain ⟨b,c,k,_,w⟩ := pairs_sat a.1
  exact ⟨b,c,⟨k,by omega,by omega⟩,w⟩
end IK.Exact
