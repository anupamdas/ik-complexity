import IK.Guards
/-! Global definitions and the finite-depth semantics of unrolling.
Atoms in the expanded language are indexed by formulas. The syntactic
length function counts a fresh atom as one symbol. -/
namespace IK
open F
variable {α : Type}

def strip (N : Model (F α)) : Model α :=
  { N with V := fun p => N.V (atom p), mono := fun l => N.mono l }

def genuine (M : Model α) : Model (F α) :=
  { M with V := M.sat, mono := fun {p _ _} l => M.persist p l }

theorem fits_genuine (M : Model α) (L : Logic) : Fits L (genuine M) ↔ Fits L M := by
  cases L <;> exact Iff.rfl
theorem fits_strip (N : Model (F α)) (L : Logic) : Fits L (strip N) ↔ Fits L N := by
  cases L <;> exact Iff.rfl

def name : F α → F (F α)
 | .bot => .bot
 | a => atom a

def layer (f : F α → F (F α)) : F α → F (F α)
 | .bot => .bot
 | .atom p => .atom (.atom p)
 | .conj a b => .conj (f a) (f b)
 | .disj a b => .disj (f a) (f b)
 | .impl a b => .impl (f a) (f b)
 | .box a => .box (f a)
 | .dia a => .dia (f a)

def clause (a : F α) := iffF (name a) (layer name a)
def meet : List (F α) → F α
 | [] => top
 | a::l => conj a (meet l)
def defs (a : F α) := meet (a.subs.map clause)
def flat (a : F α) := impl (conj (defs a) (box (defs a))) (name a)

theorem meet_sat (M : Model α) (l : List (F α)) (x : M.W) :
    M.sat (meet l) x ↔ ∀ a ∈ l, M.sat a x := by
  induction l with
  | nil => exact iff_of_true M.always (by simp)
  | cons a l ih => simp only [meet,Model.sat,ih,List.forall_mem_cons]

theorem meet_depth (l : List (F α)) (d : Nat) (h : ∀ a ∈ l, md a ≤ d) :
    (meet l).md ≤ d := by
  induction l with
  | nil => simp [meet,top,md]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    exact Nat.max_le.mpr ⟨h.1, ih h.2⟩

@[simp] theorem md_name (a : F α) : md (name a) = 0 := by
  cases a <;> rfl
@[simp] theorem len_name (a : F α) : len (name a) = 1 := by
  cases a <;> rfl

theorem defs_depth (a : F α) : (defs a).md ≤ 1 := by
  apply meet_depth
  intro b mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  cases c <;> simp [clause,iffF,layer,md]
theorem flat_depth (a : F α) : (flat a).md ≤ 2 := by
  simp only [flat,md,md_name]
  have := defs_depth a
  omega

theorem flat_length (a : F α) : (flat a).len ≤ 24*a.len + 10 := by
  have count : a.subs.length = a.len := by
    induction a <;> simp [subs,len, *] <;> omega
  have bound : ∀ l : List (F α), len (meet (l.map clause)) ≤ 12*l.length + 3 := by
    intro l
    induction l with
    | nil => simp [meet,top,len]
    | cons b l ih =>
      have : len (clause b) ≤ 11 := by cases b <;> simp [clause,iffF,len,layer]
      simp only [List.map_cons,meet,len,List.length_cons]
      omega
  have h := bound a.subs
  simp only [flat,defs,len,len_name]
  omega

theorem genuine_name (M : Model α) (a : F α) (x : M.W) :
    (genuine M).sat (name a) x ↔ M.sat a x := by cases a <;> exact Iff.rfl

theorem layer_truth (M : Model α) (N : Model (F α))
    (W : N.W → M.W)
    (le : ∀ x y, N.le x y ↔ M.le (W x) (W y))
    (r : ∀ x y, N.R x y ↔ M.R (W x) (W y))
    (onto : ∀ z, ∃ y, W y = z) (atomEq : ∀ p x, N.V (.atom p) x ↔ M.V p (W x))
    (a : F α) (x : N.W)
    (ih : ∀ b ∈ a.subs, b.len < a.len → ∀ y, N.le x y →
        (N.sat (name b) y ↔ M.sat b (W y)) ∧
        ∀ z, N.R y z → (N.sat (name b) z ↔ M.sat b (W z))) :
    N.sat (layer name a) x ↔ M.sat a (W x) := by
  cases a with
  | bot => exact Iff.rfl
  | atom p => exact atomEq p x
  | conj a b | disj a b | impl a b =>
    have i := ih a (by simp [subs, mem_subs]) (by simp [len] <;> omega)
    have j := ih b (by simp [subs, mem_subs]) (by simp [len] <;> omega)
    first
    | exact and_congr (i x (N.refl x)).1 (j x (N.refl x)).1
    | exact or_congr (i x (N.refl x)).1 (j x (N.refl x)).1
    | constructor
      · intro h z l p
        obtain ⟨y,rfl⟩ := onto z
        have m := (le _ _).mpr l
        exact (j y m).1.mp (h y m ((i y m).1.mpr p))
      · intro h y m p
        exact (j y m).1.mpr (h (W y) ((le _ _).mp m) ((i y m).1.mp p))
  | box b =>
    have i := ih b (by simp [subs,mem_subs]) (by simp [len] <;> omega)
    constructor
    · intro h y l z s
      obtain ⟨v,rfl⟩ := onto y
      obtain ⟨w,rfl⟩ := onto z
      have m := (le _ _).mpr l
      have e := (r _ _).mpr s
      exact ((i v m).2 w e).mp (h v m w e)
    · intro h y l z s
      exact ((i y l).2 z s).mpr (h _ ((le _ _).mp l) _ ((r _ _).mp s))
  | dia b =>
    have i := (ih b (by simp [subs,mem_subs]) (by simp [len] <;> omega) x (N.refl x)).2
    constructor
    · rintro ⟨y,s,p⟩
      exact ⟨W y,(r _ _).mp s,(i y s).mp p⟩
    · rintro ⟨z,s,p⟩
      obtain ⟨y,rfl⟩ := onto z
      have e := (r _ _).mpr s
      exact ⟨y,e,(i y e).mpr p⟩

theorem genuine_defs (M : Model α) (a : F α) (x : M.W) :
    (genuine M).sat (defs a) x := by
  apply (meet_sat _ _ _).mpr
  intro b m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  have e (y : M.W) : (genuine M).sat (name c) y ↔ (genuine M).sat (layer name c) y := by
    rw [genuine_name]
    symm
    apply layer_truth M (genuine M) id (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun z => ⟨z,rfl⟩) (fun _ _ => Iff.rfl)
    exact fun d _ _ u _ => ⟨genuine_name M d u, fun v _ => genuine_name M d v⟩
  exact ⟨fun y _ => (e y).mp,fun y _ => (e y).mpr⟩

theorem subs_nested {b a : F α} (h : b ∈ a.subs) : b.subs ⊆ a.subs := by
  intro c hc
  induction a with
  | atom _ | bot => simp only [subs,List.mem_singleton] at h; subst b; exact hc
  | conj a d ia id | disj a d ia id | impl a d ia id =>
    rcases List.mem_cons.mp h with rfl | m
    · exact hc
    · apply List.mem_cons_of_mem
      exact List.mem_append.mpr ((List.mem_append.mp m).imp ia id)
  | box a ia | dia a ia =>
    rcases List.mem_cons.mp h with rfl | m
    · exact hc
    · exact List.mem_cons_of_mem _ (ia m)

/-- The closed region used in the proof of global definitions. -/
def cone (N : Model α) (w y : N.W) := N.le w y ∨ ∃ u, N.le w u ∧ N.R u y
theorem cone_le (N : Model α) {w x y : N.W} (s : cone N w x) (l : N.le x y) :
    cone N w y := by
  rcases s with h | ⟨u,h,r⟩
  · exact .inl (N.trans h l)
  · obtain ⟨v,t,m⟩ := N.back r l
    exact .inr ⟨v,N.trans h m,t⟩
theorem cone_R (N : Model α) (t : N.Tr) {w x y : N.W} (s : cone N w x)
    (r : N.R x y) : cone N w y := by
  rcases s with h | ⟨u,h,e⟩
  · exact .inr ⟨x,h,r⟩
  · exact .inr ⟨u,h,t e r⟩

theorem definitions_truth (N : Model (F α)) (t : N.Tr) (a : F α) (w : N.W)
    (g : N.sat (conj (defs a) (box (defs a))) w)
    (b : F α) (m : b ∈ a.subs) (x : N.W) (s : cone N w x) :
    N.sat (name b) x ↔ (strip N).sat b x := by
  have hw : N.sat (defs a) x := by
    rcases s with l | ⟨u,l,r⟩
    · exact N.persist _ l g.1
    · exact g.2 u l x r
  have he : N.sat (clause b) x :=
    (meet_sat _ _ _).mp hw _ (List.mem_map.mpr ⟨b,m,rfl⟩)
  apply (N.eq_at he).trans
  apply layer_truth (strip N) N id (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun z => ⟨z,rfl⟩) (fun _ _ => Iff.rfl)
  intro c u lt y l
  have q := cone_le N s l
  exact ⟨definitions_truth N t a w g c (subs_nested m u) y q,
    fun z r => definitions_truth N t a w g c (subs_nested m u) z (cone_R N t q r)⟩
termination_by b.len

/-- Lemma 9.2. The reduction and its explicit size bounds are computable. -/
theorem global_definitions {L : Logic} (hl : L ≠ .k) (a : F α) :
    Valid L a ↔ Valid L (flat a) := by
  constructor
  · intro h N f _ w _ g
    exact (definitions_truth N (fits_trans hl f) a w g a (mem_subs a) w
      (.inl (N.refl w))).mpr (h (strip N) ((fits_strip N L).mpr f) w)
  · intro h M f x
    exact (genuine_name M a x).mp (h (genuine M) ((fits_genuine M L).mpr f)
      x x (M.refl x) ⟨genuine_defs M a x,fun _ _ z _ => genuine_defs M a z⟩)

theorem depth_two_reduction {L : Logic} (hl : L ≠ .k) (a : F α) :
    (Valid .k a ↔ Valid L (flat (guard 0 a))) ∧
      (flat (guard 0 a)).md ≤ 2 ∧ (flat (guard 0 a)).len ≤ 72*a.len + 10 := by
  refine ⟨(level_guards L a).trans (global_definitions hl _),flat_depth _,?_⟩
  have := flat_length (guard 0 a)
  have := guard_len 0 a
  omega
end IK
