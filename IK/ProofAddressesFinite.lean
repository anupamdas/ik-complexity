import IK.ProofFewBinary
/-! Simultaneous filtration of the fixed part of an address model.
Extra tags separate addresses and the further points. This changes
neither a circuit output nor any history obligation. -/
namespace IK.Few.Addresses
open F IPC Types Round Lifting Classical Profiles
noncomputable section
variable {n : Nat} {G a : Form} (M : Addresses n G)

inductive Token where
  | form (a : Form)
  | high
  | mark (w : Nat)
  | output (i : Nat) (b : Bool)

def tokens (G : Form) (n : Nat) := Token.high ::
  ((G.subs.map Token.form) ++ ((List.range (2^n)).map Token.mark) ++
   ((List.range n).map (fun i => Token.output i false)) ++
   ((List.range n).map (fun i => Token.output i true)))

def truth (x : M.K.W) : Token → Prop
  | .form a => holds M.val a x
  | .high => M.high x
  | .mark w => w < 2^n ∧ (M.high x ∨ x = M.addr w)
  | .output i b => M.val.v (out i b) x

def sig (x : M.K.W) (t : Token) := t ∈ tokens G n ∧ M.truth x t

def Pos := {q : Token → Prop // ∃ x, M.sig x = q}

def point (x : M.K.W) : M.Pos := ⟨M.sig x,x,rfl⟩

def finFrame : Frame where
  W := M.Pos
  le a b := ∀ t, a.val t → b.val t
  refl _ _ := id
  trans f g t h := g t (f t h)

theorem order {x y : M.K.W} (l : M.K.le x y) : M.finFrame.le (M.point x) (M.point y) := by
  rintro t ⟨h,g⟩
  refine ⟨h,?_⟩
  cases t with
  | form a => exact M.val.model.persist _ l g
  | high => exact M.rising l g
  | output => exact M.val.mono l g
  | mark w =>
    refine ⟨g.1,?_⟩
    rcases g with ⟨u,v|rfl⟩
    · exact .inl (M.rising l v)
    · exact (M.maximal _ u _ l).symm

theorem every (p : M.finFrame.W) : ∃ x, M.point x = p := by
  obtain ⟨x,e⟩ := p.property
  exact ⟨x,Subtype.ext e⟩

def observe : Form → Token
  | box (atom (.raw i)) | dia (atom (.raw i)) => .form (raw i)
  | atom (.out i b) => .output i b
  | a => .form a

def data : Point M.finFrame where
  v a x := match a with
    | atom (.out i b) => x.val (.output i b) ∨ x.val (.form a)
    | _ => x.val (observe a)
  mono := by intro a x y l; split; exact Or.imp (l _) (l _); exact l _

theorem token_form (h : a ∈ G.subs) : Token.form a ∈ tokens G n := by simp [tokens,h]

theorem token_output {i} (h : i < n) (b : Bool) : Token.output i b ∈ tokens G n := by
  cases b <;> simp [tokens,h]

theorem filtered (m : a ∈ G.subs) (h : Guarded a)
    (x : M.K.W) :
    holds M.data a (M.point x) ↔ holds M.val a x := by
  induction a generalizing x with
  | bot => exact Iff.rfl
  | atom p =>
    cases p <;> try contradiction
    · exact ⟨fun g => g.elim (fun v => v.2) (fun v => v.2),fun g => .inr ⟨token_form m,g⟩⟩
    · exact ⟨fun g => g.2,fun g => ⟨token_form m,g⟩⟩
  | box b =>
    cases b <;> try contradiction
    next p _ =>
      cases p <;> try contradiction
      next i _ =>
        have e : raw i ∈ G.subs := subs_nested m (by simp [subs,raw])
        exact ⟨fun g => (M.boxes _ _).mpr g.2,fun g => ⟨token_form e,(M.boxes _ _).mp g⟩⟩
  | dia b =>
    cases b <;> try contradiction
    next p _ =>
      cases p <;> try contradiction
      next i _ =>
        have e : raw i ∈ G.subs := subs_nested m (by simp [subs,raw])
        exact ⟨fun g => (M.diamonds _ _).mpr g.2,fun g => ⟨token_form e,(M.diamonds _ _).mp g⟩⟩
  | conj a b i j | disj a b i j | impl a b i j =>
    have u := i (subs_nested m (by simp [subs,mem_subs])) h.1
    have v := j (subs_nested m (by simp [subs,mem_subs])) h.2
    first
    | exact and_congr (u x) (v x)
    | exact or_congr (u x) (v x)
    | constructor
      · intro t y l g
        exact (v y).mp (t _ (M.order l) ((u y).mpr g))
      · intro t y l g
        obtain ⟨z,rfl⟩ := M.every y
        have q : holds M.val (impl a b) z := (l (.form (impl a b)) ⟨token_form m,t⟩).2
        exact (v z).mpr (q _ (M.K.refl _) ((u z).mp g))

theorem high_point (x : M.K.W) : (M.point x).val .high ↔ M.high x :=
  ⟨fun g => g.2,fun g => ⟨.head _,g⟩⟩

theorem marked {w : Nat} (h : w < 2^n) : (M.point (M.addr w)).val (.mark w) :=
  ⟨by simp [tokens,h],h,.inr rfl⟩

theorem addr_le {w : Nat} (h : w < 2^n) (q : M.finFrame.W)
    (e : M.finFrame.le (M.point (M.addr w)) q) :
    q = M.point (M.addr w) ∨ q.val .high := by
  obtain ⟨x,rfl⟩ := M.every q
  have g : M.high x ∨ x = M.addr w := (e _ (M.marked h)).2.2
  exact g.symm.imp (congrArg M.point) (M.high_point _).mpr

def finite (h : Guarded G) : Addresses n G where
  K := M.finFrame
  root := M.point M.root
  addr w := M.point (M.addr w)
  high q := q.val .high
  val := M.data
  rootLow u := M.rootLow ((M.high_point _).mp u)
  notRoot := by
    intro w t e
    have g := M.marked t
    rw [e] at g
    exact M.notRoot _ t ((g.2.2.resolve_left M.rootLow).symm)
  addrLow w t u := M.addrLow _ t ((M.high_point _).mp u)
  above := by
    intro p
    obtain ⟨x,rfl⟩ := M.every p
    exact M.order (M.above _)
  complete := by
    intro p
    obtain ⟨x,rfl⟩ := M.every p
    rcases M.complete x with rfl|u|⟨w,t,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ((M.high_point _).mpr u))
    · exact .inr (.inr ⟨w,t,rfl⟩)
  rising l h := l _ h
  maximal _ h := M.addr_le h
  inj := by
    intro w t v u e
    have r := M.marked t
    rw [e] at r
    exact M.inj _ t _ u (r.2.2.resolve_left (M.addrLow _ u)).symm
  correct := by
    intro p
    obtain ⟨x,rfl⟩ := M.every p
    exact (M.filtered (mem_subs _) h _).mpr (M.correct x)
  rootOut i l b t := M.rootOut i l b (t.elim (fun v => v.2) (fun v => v.2))
  read w t i e b := ⟨fun v => (M.read w t i e b).mp (v.elim (fun q => q.2) (fun q => q.2)),
    fun v => .inl ⟨token_output e b,(M.read w t i e b).mpr v⟩⟩
  boxes _ _ := Iff.rfl
  diamonds _ _ := Iff.rfl

theorem antisymm (x y : M.finFrame.W) (e : M.finFrame.le x y) (f : M.finFrame.le y x) : x = y :=
  Subtype.ext (funext fun t => propext ⟨e t,f t⟩)

theorem covered : Covered M.data.model (2^(tokens G n).length) := by
  let R (l : List Token) := ∃ x, M.sig x = (fun i => i ∈ l)
  let full := (subsets (tokens G n)).filter fun l => decide (R l)
  have f (l) (m : l ∈ full) : R l := of_decide_eq_true (List.mem_filter.mp m).2
  let values := full.attachWith R f
  let p : {l : List Token // R l} → M.Pos := fun l => ⟨fun i => i ∈ l.val,l.property⟩
  refine ⟨values.map p,?_,?_⟩
  · rw [List.length_map]
    unfold values
    rw [List.length_attachWith,← subset_length]
    exact List.length_filter_le _ _
  · intro q
    obtain ⟨x,rfl⟩ := M.every q
    let l := Search.record (tokens G n) (M.truth x)
    have g : M.sig x = (fun i => i ∈ l) := by
      funext i
      apply propext
      simp [sig,l,Search.record]
    have r : R l := ⟨x,g⟩
    apply List.mem_map.mpr
    refine ⟨⟨l,r⟩,(List.mem_attachWith _ _).mpr (List.mem_filter.mpr
      ⟨Search.record_mem _ _,decide_eq_true r⟩),Subtype.ext g.symm⟩

include M in
theorem finite_addresses (h : Guarded G) :
    ∃ B : Addresses n G, Covered B.val.model (2^(tokens G n).length) ∧
      ∀ x y, B.K.le x y → B.K.le y x → x = y := by
  exact ⟨M.finite h,M.covered,M.antisymm⟩

end
end IK.Few.Addresses
