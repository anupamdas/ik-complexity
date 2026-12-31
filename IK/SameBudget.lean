import IK.Ceiling
/-! One program in each direction preserves the given unary budget.
The value of the parameter is not compiled into the control states. -/
namespace IK.Complexity
open F Resource Resource.Stack Resource.Stack.Code  Transduce
  Input Classification Round Established
def family (v : Bool) (R : Nat → Prop) (s : Word) :=
  ∃ (r : Nat) (a : Formula), Classification.pair r a = s ∧ R r ∧
    a.md ≤ r ∧ (Valid .k a ↔ v = true)

theorem family_packet (r : Nat) (v) (R : Nat → Prop) (w : Word) :
    family v R (frame r w) ↔ R r ∧ Fragment v r w := by
  constructor
  · rintro ⟨k,a,t,h,m,u⟩
    change frame k (bits a) = frame r w at t
    have d := congrArg field t
    have y := congrArg rest t
    simp only [field_frame,Emit.ones_injective] at d
    simp only [rest_frame] at y
    subst k; exact ⟨h,a,y,m,u⟩
  · rintro ⟨g,a,rfl,h,t⟩; exact ⟨r,a,rfl,g,h,t⟩

def exportQ (b : Bool) (s : Word) :=
  field s ++ false::unroll b (fun _ => true) s
def importQ (b : Bool) (s : Word) :=
  if Scan.check (field s).length (rest s) = [] then [] else convert b s

theorem exported (b v R) (s : Word) :
    family v R (exportQ b s) ↔ lang b v R s := by
  have q : field s = ones (field s).length := by
    induction s with
    | nil => rfl
    | cons h w ih =>
      cases h
      · rw [show field (false::w) = [] from field_frame 0 w]; rfl
      · have g : field (true::w) = true::field w := by
          unfold field; rw [List.reverse_cons,List.foldl_append]; rfl
        rw [g,List.length_cons,ih,length_ones]; simp [ones,List.replicate_succ]
  rw [exportQ,q]
  change family v R (frame _ _) ↔ _
  rw [family_packet]
  cases h : parseQ s with
  | none =>
    rw [unroll,h]
    apply iff_of_false
    · exact fun g => missing_target .k v _ g.2
    · rintro ⟨r,a,t,_⟩; rw [(parseQ_iff ..).mpr t] at h; contradiction
  | some z =>
    obtain ⟨r,a⟩ := z
    obtain rfl := (parseQ_iff s r a).mp h
    have i : (field (Classification.pair r a)).length = r := by
      change (field (frame _ _)).length = _
      rw [field_frame,length_ones]
    rw [i]
    have u : unroll b (fun _ => true) (Classification.pair r a) =
        unroll b (only r) (Classification.pair r a) := by
      simp [unroll,h,only]
    rw [u,fragment]
    constructor
    · rintro ⟨g,k,c,t,rfl,l,e⟩; exact ⟨_,_,t,g,l,e⟩
    · rintro ⟨k,c,t,g,l,e⟩
      obtain ⟨rfl,rfl⟩ := Classification.unique t
      exact ⟨g,_,_,rfl,rfl,l,e⟩

theorem imported (b v R) (s : Word) :
    lang b v R (importQ b s) ↔ family v R s := by
  by_cases q : Scan.check (field s).length (rest s) = []
  · rw [importQ,if_pos q]
    apply iff_of_false (bad _ _ _)
    rintro ⟨r,a,rfl,_,g,_⟩
    change Scan.check (field (frame r (bits a))).length (rest (frame r (bits a))) = [] at q
    rw [field_frame,rest_frame,length_ones] at q
    exact (Scan.check_spec _ _).mpr ⟨a,(canonical_iff ..).mpr rfl,g⟩ q
  obtain ⟨a,t,g⟩ := (Scan.check_spec _ _).mp q
  have p := Scan.parse_fields s
  rw [t] at p
  generalize j : (field s).length = r at p g
  have e := (parseQ_iff s r a).mp p
  rw [importQ,if_neg q,← e]
  have z : Classification.pair r a = deliver false a r := rfl
  rw [z,translated]
  constructor
  · intro l
    obtain ⟨i,u,m,v',_⟩ := id l
    obtain ⟨rfl,rfl⟩ := Classification.unique m
    exact ⟨_,_,rfl,v',g,(ready b v _ _ g R v').mp l⟩
  · rintro ⟨i,u,m,v',k,y⟩
    rw [← z] at m
    obtain ⟨rfl,rfl⟩ := Classification.unique m
    exact (ready b v _ _ k R v').mpr y

theorem uniform_reductions (b v : Bool) (R : Nat → Prop) :
    ManyOne 0 (lang b v R) (family v R) ∧ ManyOne 0 (family v R) (lang b v R) ∧
    ManyOne 0 (raw b v R) (family v R) ∧ ManyOne 0 (family v R) (raw b v R) := by
  have a : Emit.Fast (lang b v R) (family v R) :=
    ⟨_,field_poly.append ((total_unroll b).cons false),exported b v R⟩
  have t : Emit.Fast (family v R) (lang b v R) :=
    ⟨_,(Scan.compiled field_poly rest_poly).ifNil (.const []) (convert_poly b),imported b v R⟩
  exact ⟨a.cost,t.cost,((normalize_spec b v R).thenDo a).cost,(t.thenDo (include_query b v R)).cost⟩
end IK.Complexity
