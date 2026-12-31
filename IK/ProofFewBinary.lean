import IK.ProofFew
import IK.ExactBinary
/-! Passage to the binary alphabet of the decision procedure, preserving
the exact set of modal names, the fragment, and every IPC stage. -/
namespace IK.Few.Binary
open F IPC Types Round Resource.Input Resource.Writer
variable {n : Nat} {a d : Form} {l : List Form}

def Simple : F Nat → Prop
  | disj _ _ | dia _ => False
  | impl a b | conj a b => Simple a ∧ Simple b
  | box a => Simple a
  | _ => True

def Names (a : F Nat) (l : List (F Nat)) :=
  l.Nodup ∧ ∀ d, d ∈ l ↔ d ∈ a.subs ∧ Modal d

abbrev idx (a : Form) (p : Label) := Resource.Writer.find p (names a)

theorem clean (h : Clean a) (f : Label → Nat) : Simple (a.rename f) := by
  induction a with
  | box a i => exact i h
  | conj a b i j | impl a b i j => exact ⟨i h.1,j h.2⟩
  | _ => first | trivial | contradiction

theorem subnames (h : d ∈ a.subs) : names d ⊆ names a := by
  induction a with
  | bot | atom => simp [subs] at h; subst d; exact fun _ u => u
  | box a i | dia a i =>
    rcases List.mem_cons.mp h with rfl|u
    · exact fun _ u => u
    · exact i u
  | conj a b i j | disj a b i j | impl a b i j =>
    simp [subs] at h
    rcases h with rfl|u|u
    · exact fun _ u => u
    · exact fun _ h => List.mem_append.mpr (.inl (i u h))
    · exact fun _ h => List.mem_append.mpr (.inr (j u h))

theorem renamed (h : StockIs a l) : Names (number a) (l.map (F.rename (idx a))) := by
  have inv (d : Form) (e : d ∈ l) :
      (d.rename (idx a)).rename (Exact.decode Label.stop (names a)) = d :=
    Exact.recover _ _ _ (subnames ((h.2 d).mp e).1)
  have modal (d : Form) : Modal (d.rename (idx a)) ↔ Modal d := by cases d <;> exact Iff.rfl
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ h.1
    intro x y g b n t
    exact n ((inv _ g).symm.trans ((congrArg (F.rename (Exact.decode Label.stop (names a))) t).trans
      (inv _ b)))
  · intro d
    change _ ↔ d ∈ (a.rename (idx a)).subs ∧ _
    rw [← Exact.rename_subs]
    constructor
    · intro u
      obtain ⟨b,t,rfl⟩ := List.mem_map.mp u
      obtain ⟨v,j⟩ := (h.2 _).mp t
      exact ⟨List.mem_map_of_mem v,(modal _).mpr j⟩
    · rintro ⟨u,v⟩
      obtain ⟨b,t,rfl⟩ := List.mem_map.mp u
      exact List.mem_map_of_mem ((h.2 _).mpr ⟨t,(modal _).mp v⟩)

def Delay (n : Nat) (a : F Nat) :=
  a.md = 2 ∧ a.len ≤ 60900*n ∧ (bits a).length ≤ (4+2*(n.log2+17))*(60900*n) ∧
  Valid .k4 a ∧ ∀ r, Ent (Established.stage true a.subs r) (sharp a) ↔ 2^n ≤ r

theorem delay (h : ExactDelay n a) : Delay n (number a) := by
  obtain ⟨u,v,t⟩ := h
  have b : (names a).length < 2^(n.log2+17) := by
    have q := count a
    have z : n < 2^(n.log2+1) := Nat.lt_log2_self
    rw [show n.log2+17 = n.log2+1+16 by omega,Nat.pow_add]
    omega
  have length (a : Form) : (a.rename (idx a)).len = a.len := by
    have k (f : Label → Nat) : (a.rename f).len = a.len := by
      induction a <;> simp [rename,len, *]
    exact k _
  refine ⟨(Resource.Writer.depth _).trans u, Nat.le_trans (Nat.le_of_eq (length a)) v,
    Nat.le_trans (Exact.bits_estimate _ _ _ b) (Nat.mul_le_mul_left _ v),
    (Resource.Writer.valid _ _).mpr (Round.sound ((t _).mpr (Nat.le_refl _))),?_⟩
  intro r
  exact (Established.unrolling _ _ _ (md_sharp _) _).trans
    ((Exact.number_iff Label.stop a true r).trans (t r))

theorem few (n : Nat) (h : 0 < n) :
    (∃ a : F Nat, Delay n a ∧ Simple a) ∧
    (∃ a b c d e f g : F Nat, Delay n a ∧ Names a [box b,box c,box d,box e,box f,box g]) ∧
    (∃ a b c d e f : F Nat, Delay n a ∧ Names a [box b,box c,box d,box e,dia f]) := by
  obtain ⟨a,u,v⟩ := no_disj_dia n h
  obtain ⟨b,_,_,_,_,_,_,w,t⟩ := six_boxes n h
  obtain ⟨c,_,_,_,_,_,q,j⟩ := four_one n h
  exact ⟨⟨_,delay u,clean v _⟩,⟨_,_,_,_,_,_,_,delay w,renamed t⟩,⟨_,_,_,_,_,_,delay q,renamed j⟩⟩

end IK.Few.Binary
