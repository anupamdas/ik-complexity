import IK.ProofHistory
/-! Valuations for the lower bound. Addresses only need to be
maximal outside a fixed upward-closed set of further points. -/
namespace IK.Few
open F IPC Types Round Lifting Classical
variable {K : Frame} {X Y : Point K} {x y : K.W} {n i w : Nat} {G a : Form} {P : PI}

structure Addresses (n : Nat) (G : Form) where
  K : Frame
  root : K.W
  addr : Nat → K.W
  high : K.W → Prop
  val : Point K
  rootLow : ¬high root
  notRoot : ∀ w, w < 2^n → addr w ≠ root
  addrLow : ∀ w, w < 2^n → ¬high (addr w)
  above : ∀ x, K.le root x
  complete : ∀ x, x = root ∨ high x ∨ ∃ w, w < 2^n ∧ x = addr w
  rising : ∀ {x y}, K.le x y → high x → high y
  maximal : ∀ w, w < 2^n → ∀ y, K.le (addr w) y → y = addr w ∨ high y
  inj : ∀ w, w < 2^n → ∀ v, v < 2^n → addr w = addr v → w = v
  correct : ∀ x, holds val G x
  rootOut : ∀ i, i < n → ∀ b, ¬ val.v (out i b) root
  read : ∀ w, w < 2^n → ∀ i, i < n → ∀ b, val.v (out i b) (addr w) ↔ w.testBit i = b
  boxes : ∀ i x, val.v (box (raw i)) x ↔ val.v (raw i) x
  diamonds : ∀ i x, val.v (dia (raw i)) x ↔ val.v (raw i) x

structure Log (n : Nat) where
  last : Nat
  used : List Nat
  mem : last ∈ used
  ran : ∀ i ∈ used, i < 2^n

theorem Log.valid (T : Log n) : T.last < 2^n := T.ran _ T.mem
def Log.add (T : Log n) (w : Nat) (h : w < 2^n) : Log n where
  last := w
  used := w :: T.used
  mem := .head _
  ran := by
    intro i f; rcases List.mem_cons.mp f with rfl|v; exact h; exact T.ran i v

theorem available (T : Log n) (h : T.used.length < 2^n) : ∃ w, w < 2^n ∧ w ∉ T.used := by
  apply byContradiction
  intro u
  have sub : List.range (2^n) ⊆ T.used :=
    fun w m => byContradiction (fun v => u ⟨w,List.mem_range.mp m,v⟩)
  have z := Diagram.nodup_le List.nodup_range sub
  rw [List.length_range] at z
  omega

namespace Addresses
variable (M : Addresses n G) (T : Log n) {x y : M.K.W}

def used (x : M.K.W) := M.high x ∨ ∃ w ∈ T.used, x = M.addr w

theorem used_up (h : M.K.le x y) : M.used T x → M.used T y := by
  rintro (v|⟨w,b,rfl⟩)
  · exact .inl (M.rising h v)
  · rcases M.maximal _ (T.ran _ b) y h with u|u
    · exact .inr ⟨w,b,u⟩
    · exact .inl u

theorem off_up (h : M.K.le x y) (g : x ≠ M.root) : y ≠ M.root := by
  rintro rfl
  rcases M.complete x with r|v|⟨w,b,rfl⟩
  · exact g r
  · exact M.rootLow (M.rising h v)
  · exact M.rootLow ((M.maximal _ b _ h).resolve_left (Ne.symm (M.notRoot _ b)))

def values : Form → M.K.W → Prop
  | atom .stop | box (atom .stop) => fun x => x ≠ M.root
  | atom .final => M.high
  | atom (.bit i) => fun _ => T.last.testBit i = true
  | box (.impl ..) => M.used T
  | box (.conj ..) => fun _ => True
  | a => M.val.v a

def atLog : Point M.K where
  v := M.values T
  mono := by
    intro a x y l
    cases a with
    | atom p => cases p <;> first | exact M.off_up l | exact M.rising l | exact id | exact M.val.mono l
    | box b =>
      cases b with
      | atom p => cases p <;> first | exact M.off_up l | exact M.val.mono l
      | _ => first | exact M.used_up T l | exact id | exact M.val.mono l
    | _ => exact M.val.mono l

theorem fixed {a : Form} (h : Guarded a) (x : M.K.W) :
    holds (M.atLog T) a x ↔ holds M.val a x := by
  induction a generalizing x with
  | bot => exact Iff.rfl
  | atom i => cases i <;> first | contradiction | exact Iff.rfl
  | box a | dia a =>
    cases a <;> try contradiction
    next i _ => cases i <;> first | contradiction | exact Iff.rfl
  | conj a b i j | disj a b i j | impl a b i j =>
    first
    | exact and_congr (i h.1 x) (j h.2 x)
    | exact or_congr (i h.1 x) (j h.2 x)
    | exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i h.1 y) (j h.2 y))

theorem pattern (x : M.K.W) : Pattern n T.last (M.atLog T) x := by
  intro i _
  cases e : T.last.testBit i
  · exact fun _ _ g => Bool.false_ne_true (e.symm.trans g)
  · exact e

theorem address_A (b : w < 2^n) : holds (M.atLog T) (A n) (M.addr w) ↔ w = T.last := by
  rw [(M.pattern T _).iffD]
  exact ⟨fun h => Binary.bit_eq b T.valid (fun i j => (M.read w b i j _).mp (h i j)),
    fun h i j => (M.read w b i j _).mpr (by rw [h])⟩

theorem no_A (hn : 0 < n) : ¬holds (M.atLog T) (A n) M.root :=
  fun h => M.rootOut 0 hn _ ((M.pattern T _).iffD.mp h _ hn)

theorem no_C : ¬holds (M.atLog T) (C n) (M.addr T.last) :=
  fun h => M.addrLow _ T.valid (h _ (M.K.refl _) ((M.address_A T T.valid).mpr rfl))

theorem root_no_C : ¬holds (M.atLog T) (C n) M.root :=
  fun h => M.no_C T ((M.atLog T).model.persist _ (M.above _) h)

theorem off_C (b : w < 2^n) (g : w ≠ T.last) : holds (M.atLog T) (C n) (M.addr w) := by
  intro y l v
  rcases M.maximal _ b y l with rfl|u
  · exact (g ((M.address_A T b).mp v)).elim
  · exact u

theorem facts (hn : 0 < n) (h : Guarded G) (x : M.K.W) : holds (M.atLog T) (H n G) x := by
  refine ⟨(M.fixed T h x).mpr (M.correct x),each_at.mpr ?_,?_,?_,fun _ _ => id⟩
  · intro i b y _ f z l g
    have r := M.pattern T z i (List.mem_range.mp b)
    cases e : T.last.testBit i <;> rw [e] at r
    · exact g _ (M.K.refl _) r
    · exact f _ l r
  · intro y _ v
    rcases M.complete y with rfl|u|⟨w,b,rfl⟩
    · exact (M.no_A T hn v).elim
    · exact Or.inl u
    · exact Or.inr ⟨w,(M.address_A T b).mp v ▸ T.mem,rfl⟩
  · intro y _ v e
    subst y
    exact M.root_no_C T v

end Addresses
end IK.Few
