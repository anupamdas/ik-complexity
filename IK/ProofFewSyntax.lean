import IK.ProofAppendix
import IK.AllWords
/-! The common formula of Appendix B. Gate and output letters are
separate from the part of the valuation changed by a history. -/
namespace IK.Few
open F IPC Types Round Lifting

inductive Label where
  | bit (i : Nat)
  | final | stop
  | out (i : Nat) (e : Bool)
  | raw (i : Nat)
  | gate (level index : Nat) (sign : Bool)
deriving DecidableEq, Repr

abbrev Form := F Label
abbrev Point (K : Frame) := Tuple K Label
abbrev PI := Pitts Form
variable {K : Frame} {X Y : Point K} {x y : K.W} {n i w : Nat} {G a : Form}

def bit (i) := atom (Label.bit i)
def out (i e) := atom (Label.out i e)
def raw (i) := atom (Label.raw i)
def t := atom Label.stop
def f := atom Label.final

def each {α : Type} (l : List α) (g : α → Form) := meet (l.map g)
abbrev holds (X : Point K) (a : Form) (x : K.W) := X.atF (sharp a) x

theorem each_at {α : Type} {l : List α} {g : α → Form} :
    holds X (each l g) x ↔ ∀ i ∈ l, holds X (g i) x := by
  induction l with
  | nil => exact iff_of_true X.model.always (by simp)
  | cons i l ih =>
    change holds X (g i) x ∧ holds X (each l g) x ↔ _
    rw [ih,List.forall_mem_cons]

theorem each_head {α : Type} {l : List α} {g : α → Form} (u : Modal a) :
    a ∈ (each l g).subs ↔ ∃ i ∈ l, a ∈ (g i).subs := by
  induction l with
  | nil => cases a <;> first | contradiction | simp [each,meet,top,subs]
  | cons i l ih =>
    have b : a ≠ conj (g i) (each l g) := by rintro rfl; contradiction
    change a ∈ (conj (g i) (each l g)).subs ↔ _
    simp [subs,b,ih,or_and_right,exists_or]

theorem each_len {α : Type} {l : List α} {g : α → Form} {k : Nat}
    (h : ∀ i ∈ l, (g i).len ≤ k) : (each l g).len ≤ l.length*(k+1)+3 := by
  induction l with
  | nil => simp [each,meet,top,len]
  | cons i l ih =>
    have u := ih (fun j m => h _ (.tail _ m))
    have v := h _ (.head _)
    change (conj (g i) (each l g)).len ≤ _
    rw [len,List.length_cons,Nat.succ_mul]
    omega

def lit (i : Nat) (e : Bool) := if e then bit i else impl (bit i) bot
def oneA (i) := conj (impl (lit i false) (out i false)) (impl (lit i true) (out i true))
def A (n) := each (List.range n) oneA
def C (n) := impl (A n) f
def J (i) := impl (impl (bit i) t) (impl (impl (impl (bit i) bot) t) t)
def H (n) (G : Form) := conj G (conj (each (List.range n) J)
    (conj (impl (A n) (box (C n))) (conj (impl (C n) t) (impl (box t) t))))
def formula (n) (G : Form) := impl (conj (H n G) (box (H n G))) t
def stock (n) (G : Form) := (formula n G).subs

def Guarded : Form → Prop
  | atom (.gate ..) | atom (.out ..) | bot => True
  | box (atom (.raw _)) | dia (atom (.raw _)) => True
  | conj a b | disj a b | impl a b => Guarded a ∧ Guarded b
  | _ => False

def Clean : Form → Prop
  | disj _ _ | dia _ => False
  | impl a b | conj a b => Clean a ∧ Clean b
  | box a => Clean a
  | _ => True

def Transfers (n : Nat) (G : Form) :=
  ∀ {K : Frame} {X Y : Point K} {x}, Edge G.subs X Y x → holds X G x → holds Y G x →
    ∀ i, i < n → ∀ e, Y.v (out i e) x → X.v (out i e) x

structure Tests (n : Nat) (G : Form) : Prop where
  guarded : Guarded G
  transfers : Transfers n G

def Primitive : Form → Prop
  | box (atom (.raw _)) | dia (atom (.raw _)) => True
  | _ => False

theorem primitive (h : Guarded G) (u : Modal a) (m : a ∈ G.subs) : Primitive a := by
  induction G with
  | bot | atom =>
    simp [subs] at m; subst a; contradiction
  | conj b c i j | disj b c i j | impl b c i j =>
    simp [subs] at m
    rcases m with rfl|m|m
    · contradiction
    · exact i h.1 m
    · exact j h.2 m
  | box b | dia b =>
    cases b <;> try contradiction
    next p _ =>
      cases p <;> try contradiction
      simp [subs] at m
      rcases m with rfl|rfl
      · trivial
      · contradiction

theorem mono_edge {R S : List Form} (v : R ⊆ S) (e : Edge S X Y x) : Edge R X Y x :=
  edge (fun _ l _ m => (e.more l).bx (v m)) (fun _ l _ m => (e.more l).dm (v m))

theorem guarded_depth (h : Guarded G) : G.md ≤ 1 := by
  induction G with
  | bot | atom => exact Nat.zero_le _
  | conj b c i j | disj b c i j | impl b c i j => exact Nat.max_le.mpr ⟨i h.1,j h.2⟩
  | box b | dia b => cases b <;> first | contradiction | exact Nat.le_refl _

theorem each_clean {α : Type} (l : List α) (g : α → Form) (h : ∀ i, Clean (g i)) :
    Clean (each l g) := by
  induction l with
  | nil => exact ⟨trivial,trivial⟩
  | cons i l ih => exact ⟨h i,ih⟩

theorem clean (h : Clean G) : Clean (formula n G) := by
  have b : Clean (A n) := each_clean _ _ (by intro i; simp [Clean,oneA,lit,bit,out])
  have v : Clean (each (List.range n) J) := each_clean _ _ (by intro i; simp [J,bit,t,Clean])
  simp [formula,H,Clean,h,b,C,t,f,v]

theorem depth_A (n : Nat) : (A n).md = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply meet_depth
  intro u m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact Nat.le_refl _

theorem depth (n : Nat) (h : Guarded G) : (formula n G).md = 2 := by
  have g : (each (List.range n) J).md = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply meet_depth
    intro u m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact Nat.le_refl _
  have j := guarded_depth h
  simp only [formula,H,C,t,f,md,depth_A,g]
  omega

theorem length (n : Nat) (G : Form) : (formula n G).len ≤ 2*G.len + 104*n + 100 := by
  have h : (A n).len ≤ n*(12+1)+3 := by
    simpa using each_len (l:=List.range n) (g:=oneA) (k:=12) (fun i _ => by simp [oneA,lit,bit,out,len])
  have g : (each (List.range n) J).len ≤ n*(12+1)+3 := by
    simpa using each_len (l:=List.range n) (g:=J) (k:=12) (fun i _ => by simp [J,bit,t,len])
  simp only [formula,H,C,t,f,len]
  omega

theorem stockG : G.subs ⊆ stock n G := by
  intro a m
  simp [stock,formula,H,subs,m]

theorem mem_t : box t ∈ stock n G := by simp [stock,formula,H,subs,mem_subs]
theorem mem_C : box (C n) ∈ stock n G := by simp [stock,formula,H,subs,mem_subs]
theorem mem_H : box (H n G) ∈ stock n G := by
  simp [stock,formula,subs,mem_subs]

theorem nonmodal {b : Form} (m : a ∈ b.subs) (z : b.md = 0) (u : Modal a) : False := by
  induction b with
  | atom | bot => simp [subs] at m; subst a; contradiction
  | box | dia => simp [md] at z
  | conj b c i j | disj b c i j | impl b c i j =>
    simp only [md] at z
    simp [subs] at m
    rcases m with rfl|m|m
    · contradiction
    · exact i m (by omega)
    · exact j m (by omega)

theorem heads (u : Modal a) (m : a ∈ stock n G) :
    a = box t ∨ a = box (C n) ∨ a = box (H n G) ∨ a ∈ G.subs := by
  have b : a ∉ (A n).subs := fun v => nonmodal v (depth_A n) u
  have g : a ∉ (each (List.range n) J).subs := by
    intro h
    obtain ⟨i,_,s⟩ := (each_head u).mp h
    exact nonmodal s rfl u
  have c : a ∉ (C n).subs := fun v => nonmodal v (by simp [C,f,md,depth_A]) u
  by_cases e : a = box (H n G)
  · exact .inr (.inr (.inl e))
  have p : a ∉ t.subs := fun v => nonmodal v rfl u
  have h : a ∈ (H n G).subs := by
    simp only [stock,formula,subs,List.mem_cons,List.mem_append,or_assoc] at m
    rcases m with rfl|rfl|v|w|v|v
    · contradiction
    · contradiction
    · exact v
    · contradiction
    · exact v
    · exact (p v).elim
  simp only [H,subs,List.mem_cons,List.mem_append,or_assoc] at h
  rcases h with rfl|v|rfl|v|rfl|rfl|v|v|w|rfl|rfl|v|v|rfl|v|w|z
  all_goals first | contradiction | exact .inl v | exact .inr (.inl v) | exact .inr (.inr (.inr v))

end IK.Few
