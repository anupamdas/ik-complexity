import IK.AuditClaims
/-! Polynomial-height towers with polynomial-time reductions.
Adapt the proofs in TowerBounds, TowerPadding and TowerDecision to keep
the height polynomial. For hardness, instantiate the uniform construction
with a polynomial-time unary clock.
-/
namespace AuditPolynomial
open IK IK.Resource IK.Resource.Stack IK.Resource.Stack.Code IK.Profiles IK.Machine
open AuditMachine
def SmallTime (L : Resource.Binary) :=
  ∃ H, Polynomial H ∧ DTime L (fun n => tower 1 (H n + 1))

def PolyTall (f : Nat → Nat) := ∃ H, Bound 0 H ∧ ∀ n, f n ≤ tower 1 (H n)

namespace PolyTall
variable {f g : Nat → Nat} {d : Nat}

theorem mono (a : PolyTall f) (e : ∀ n, g n ≤ f n) : PolyTall g := by
  obtain ⟨H,b,u⟩ := a
  exact ⟨H,b,fun n => Nat.le_trans (e _) (u n)⟩
theorem base : PolyTall id :=
  ⟨id,Bound.base 0,fun n => tower_input n 0⟩

theorem post (a : PolyTall f) (e : Bound d g) : PolyTall (fun n => g (f n)) := by
  obtain ⟨H,b,u⟩ := a
  obtain ⟨p,h,t⟩ := e
  obtain ⟨k,_,v⟩ := Clock.majorant h d
  refine ⟨_,b.add (Bound.const 0 k),fun n => ?_⟩
  apply Nat.le_trans (t (f n))
  apply Nat.le_trans (v _)
  rw [← Clock.shift]
  exact tower_mono (u _) _

theorem of_bound (e : Bound d f) : PolyTall f := base.post e
theorem const (n : Nat) : PolyTall (fun _ => n) := of_bound (Bound.const 0 n)
theorem pair (a : PolyTall f) (b : PolyTall g) :
    ∃ B, PolyTall B ∧ ∀ n, f n ≤ B n ∧ g n ≤ B n := by
  obtain ⟨H,u,e⟩ := a
  obtain ⟨K,v,t⟩ := b
  have x := u.add v
  exact ⟨fun n => tower 1 (H n+K n),⟨_,x,fun _ => Nat.le_refl _⟩,
    fun n => ⟨Nat.le_trans (e _) (level_mono _ (Nat.le_add_right _ _)),
      Nat.le_trans (t _) (level_mono _ (Nat.le_add_left _ _))⟩⟩

theorem add (a : PolyTall f) (b : PolyTall g) : PolyTall (fun n => f n+g n) := by
  obtain ⟨B,h,u⟩ := a.pair b
  exact (h.post ((Bound.base 0).add (Bound.base 0))).mono
    (fun n => Nat.add_le_add (u n).1 (u n).2)

theorem mul (a : PolyTall f) (b : PolyTall g) : PolyTall (fun n => f n*g n) := by
  obtain ⟨B,h,u⟩ := a.pair b
  exact (h.post ((Bound.base 0).mul (Bound.base 0))).mono
    (fun n => Nat.mul_le_mul (u n).1 (u n).2)

theorem height (a : Bound 0 f) (b : Bound 0 g) : PolyTall (fun n => tower (f n) (g n)) :=
  ⟨_,a.add b,fun _ => tower_input ..⟩

theorem in_place (a : PolyTall f) : PolyTall (inPlaceTime f) :=
  (((const 2).add a).add (((const 2).mul base).add (const 1))).add
    (((const 4).mul a).add (const 3))
end PolyTall

theorem lowDecider {T f} (e : InPlace f T) (h : PolyTall T) :
    SmallTime (fun w => f w ≠ []) := by
  obtain ⟨c,p⟩ := e 0 1 (by decide)
  have out : c.machine.Outputs f (fun w => T w.length) (fun w => w.length + T w.length) := by
    intro w
    have g : Free (init w) 1 := by intro i v; simp [init,show i ≠ 0 by omega]
    obtain ⟨t,r,u⟩ := p _ _ g (show (init w 0).length ≤ w.length by simp [init])
    exact ⟨_,_,_,complete r (Nat.add_le_add_left u _),u,
      by rw [show c.machine.input = c.slot 0 from rfl,Op.at_slot List.mem_cons_self,here]; simp [init]⟩
  have t := c.machine.test.simulation (c.machine.test_run out)
  letI : DecidableEq (Letter c.Reg) := c.machine.test.decideLetter
  obtain ⟨H,⟨r,j,b⟩,s⟩ := (((PolyTall.const 2).mul (PolyTall.base.add h)).add (PolyTall.const 3)).mul
    (h.add (PolyTall.const 1))
  refine ⟨r,j,_,_,inferInstance,inferInstance,c.machine.test.compile,fun w => ?_⟩
  obtain ⟨k,v,e,x,y⟩ := t w
  exact ⟨_,k,v,e,Nat.le_trans (Nat.le_trans x (s w.length))
    (level_mono _ (Nat.le_succ_of_le (b _))),y⟩
def PolyBuild (f : Word → Word) := ∃ T, PolyTall T ∧ Builds f T
namespace PolyBuild
variable {f g : Word → Word} {d : Nat}

theorem promote (h : Realizes d f) : PolyBuild f := by
  obtain ⟨_,u,x⟩ := h
  exact ⟨_,PolyTall.of_bound u,x⟩

theorem append (a : PolyBuild f) (b : PolyBuild g) : PolyBuild (fun w => f w ++ g w) := by
  obtain ⟨_,u,x⟩ := a; obtain ⟨_,v,y⟩ := b
  exact ⟨_,((PolyTall.const 1).add v).add u,x.append y⟩

theorem compose (a : PolyBuild f) (b : Realizes d g) : PolyBuild (fun w => g (f w)) := by
  obtain ⟨_,u,x⟩ := a; obtain ⟨_,v,y⟩ := b
  exact ⟨_,(((PolyTall.const 2).add u).add (u.post v)).add
    (((PolyTall.const 2).mul u).add (PolyTall.const 1)),x.compose y⟩

theorem congr (a : PolyBuild f) (e : ∀ w, f w = g w) : PolyBuild g := by
  rw [← funext e]; exact a

theorem decides {L : Binary} (a : PolyBuild f) (p : ∀ w, f w ≠ [] ↔ L w) : SmallTime L := by
  obtain ⟨_,u,x⟩ := a
  have g : (fun w => f w ≠ []) = L := funext (fun w => propext (p w))
  rw [← g]; exact lowDecider x.inPlace u.in_place

theorem pair_input (a : PolyBuild f) : PolyBuild (fun w => pair w (f w)) := by
  have p : Poly (fun w => frame w.length w) := frames (Unary.length 0) Realizes.identity
  exact ((promote p).append a).congr (by intro w; simp [pair,frame])
end PolyBuild

theorem short_tower {f g : Word → Word} (a : Poly f) (b : Poly g) :
    PolyBuild (fun w => ones (tower (f w).length (g w).length)) := by
  obtain ⟨T,e,x⟩ := a.map (fun _ => true)
  obtain ⟨U,h,y⟩ := b
  obtain ⟨V,u,z⟩ := (Unary.length 0).exp
  let A := fun n => tower (T n) (U n)
  have t : PolyTall A := PolyTall.height e h
  have s : ∀ _ : Bool, InPlace exponent (inPlaceTime V) := fun _ => z.inPlace
  have q : Bounded (fun w => (f w).map (fun _ => true)) g (fun x _ => exponent x) A := by
    intro w n r l v p
    have d := x.output r
    rw [List.length_map] at d
    have c := y.output r
    rw [p,List.length_append] at c
    dsimp only
    rw [via_fold,List.map_const',← show ones (f w).length = List.replicate (f w).length true from rfl,
      iterate_exp,length_ones]
    exact Nat.le_trans (tower_mono d _) (level_mono _ (by omega : l.length ≤ U n))
  have m := x.fold y s q
  have w := PolyTall.of_bound h
  have tall : PolyTall (foldTime T U A (inPlaceTime V)) :=
    ((((PolyTall.const 3).add (PolyTall.of_bound e)).add w).add
      ((w.mul ((t.post (inPlace_bound u)).add (PolyTall.const 1))).add (PolyTall.const 1))).add
        (((PolyTall.const 4).mul t).add (PolyTall.const 3))
  refine PolyBuild.congr ⟨_,tall,m⟩ (fun w => ?_)
  rw [via_fold,List.map_const']
  exact iterate_exp ..

theorem short_padding {d : Nat} {f : Word → Word} {L : Binary}
    {x y : Word → Word} (a : Poly x) (b : Poly y)
    (h : Realizes d f)
    (p : ∀ w, f (pair w (ones (tower (x w).length (y w).length))) ≠ [] ↔ L w) :
    SmallTime L :=
  (((short_tower a b).pair_input).compose h).decides p

theorem short_pad {L : Binary} {f : Word → Word} (h : Realizes 1 f)
    (p : ∀ w, f (pair w (ones (Profiles.tower (w.length+3) (w.length+1)))) ≠ [] ↔ L w) :
    SmallTime L := by
  have a : Poly (fun w => ones (w.length+3)) := (Unary.length 0).add (Unary.const 0 3)
  have b : Poly (fun w => ones (w.length+1)) := (Unary.length 0).add (Unary.const 0 1)
  apply short_padding a b h
  simpa only [length_ones] using p

open Classical IK.Matrix IK.Resource.Scan
theorem short_failure : SmallTime (Input.Language false) := by
  apply short_pad solve
  intro w
  simp only [left_pair,right_pair,length_ones,ne_eq,flag_nil,not_not]
  exact counter_iff w _ (Nat.le_refl _)

theorem short_validity : SmallTime (Input.Language true) := by
  have a : Poly (fun w => well (left w)) := Realizes.identity.fst.compose poly_well
  apply short_pad (solve.ifNil (a.lift (by decide)) (.const []))
  intro w
  simp only [left_pair,right_pair,length_ones,flag_nil]
  rw [← valid_iff _ _ (Nat.le_refl _)]
  rw [limit]; split <;> simp_all

theorem short_time (v : Bool) : SmallTime (Input.Language v) := by
  cases v
  · exact short_failure
  · exact short_validity

def PolyHeight (L : Resource.Binary) :=
  ∃ k : Nat, UsesTime L (fun n => tower 1 ((n+2)^k))

theorem normalized (L : Resource.Binary) : SmallTime L ↔ PolyHeight L := by
  constructor
  · rintro ⟨p,h,t⟩
    obtain ⟨k,e⟩ := TM.power_majorant (h.add (Polynomial.const 1))
    obtain ⟨Q,Γ,C,r⟩ := (AuditMachine.time ..).mp t
    refine ⟨k,Q,Γ,C,fun w => ?_⟩
    obtain ⟨t,b,a,z,u⟩ := r w
    exact ⟨t,b,a,Nat.le_trans z (level_mono 1 (e _)),u⟩
  · rintro ⟨k,r⟩
    obtain ⟨Q,Γ,C,r⟩ := r
    refine ⟨_,powerPoly k,(AuditMachine.time ..).mpr ⟨Q,Γ,C,fun w => ?_⟩⟩
    obtain ⟨t,b,a,z,u⟩ := r w
    exact ⟨t,b,a,Nat.le_trans z (level_mono 1 (Nat.le_succ _)),u⟩

theorem fast {L : Resource.Binary} (v : Bool) (a : PolyHeight L) :
    Emit.Fast L (Input.Language v) := by
  obtain ⟨p,h,Q,Γ,q,z,D,g⟩ := (normalized L).mpr a
  letI : DecidableEq Q := q
  letI : DecidableEq Γ := z
  obtain ⟨_,w⟩ := D.uniform v (d:=0) g h
  exact Emit.uniform_map D v Emit.printer w

def Hard (B : Resource.Binary) := ∀ L, PolyHeight L → Reduces 0 L B

open IK.Resource.Transduce
theorem ik (v : Bool) :
    let B := AuditClaims.formulas .k v (fun _ => True)
    PolyHeight B ∧ Hard B := by
  rw [← AuditClaims.full]
  exact ⟨(normalized ..).mp (short_time v),fun _ h => (reduces ..).mp (fast v h).cost⟩

theorem transitive (J : Logic) (j : J ≠ .k) (v : Bool) {d : Nat} (h : 2 ≤ d) :
    Hard (AuditClaims.formulas J v (fun _ => True)) ∧ Hard (AuditClaims.formulas J v (· ≤ d)) := by
  rw [← AuditClaims.full,← AuditClaims.restricted]
  constructor
  · intro L a
    apply (reduces ..).mp
    exact ((fast v a).thenDo ⟨_,guarded_poly,guard_correct J v⟩).cost
  · intro L a
    apply (reduces ..).mp
    exact ((fast v a).thenDo ⟨_,collapse_poly,collapse_spec j v h⟩).cost

-- Specialize the preprocessing lemma in PreTime.lean to polynomial inputs.
theorem polyPad {f : Word → Word} (h : Realizes 0 f) :
    PolyBuild (fun w => pair (f w) (ones (Matrix.limit (f w).length))) := by
  have t := short_tower ((h.cons true).cons true |>.cons true) (h.cons true)
  have r : Realizes 0 (fun w => frame (f w).length (f w)) := by
    apply ((h.map (fun _ => true)).append (h.cons false)).congr
    intro w; rw [List.map_const']; rfl
  exact ((PolyBuild.promote r).append t).congr (by
    intro w; simp only [pair,frame,List.length_cons,Matrix.limit,List.append_assoc,List.cons_append])

theorem pre_small (v : Bool) {L : Resource.Binary} (h : Emit.Fast L (Input.Language v)) :
    SmallTime L := by
  obtain ⟨f,a,p⟩ := h
  have u := polyPad a
  cases v
  · apply (u.compose Matrix.solve).decides
    intro w
    simp only [left_pair,right_pair,length_ones,ne_eq,flag_nil,Classical.not_not]
    exact (Matrix.counter_iff _ _ (Nat.le_refl _)).trans (p w)
  · have g : Poly (fun w => Scan.well (left w)) := Realizes.identity.fst.compose Scan.poly_well
    apply (u.compose (Matrix.solve.ifNil (g.lift (by decide)) (.const []))).decides
    intro w
    simp only [left_pair,right_pair,length_ones,flag_nil]
    rw [← p w,← Matrix.valid_iff _ _ (Nat.le_refl _)]
    split <;> simp_all
open IK.Complexity IK.Classification IK.Emit
def CompletePH (B : Resource.Binary) := PolyHeight B ∧ Hard B

theorem rounds (b v : Bool) :
    CompletePH (lang b v (fun _ => True)) ∧ CompletePH (raw b v (fun _ => True)) := by
  have u : Fast (lang b v (fun _ => True)) (Input.Language v) := by
    refine ⟨_,total_unroll b,fun w => ?_⟩
    simpa using language b v (fun _ => true) w
  refine ⟨⟨(normalized ..).mp (pre_small v u), ?_⟩,
    ⟨(normalized ..).mp (pre_small v ((normalize_spec ..).thenDo u)),?_⟩⟩
  · intro _ h
    exact (reduces ..).mp ((fast v h).thenDo (all_return b v)).cost
  · intro _ h
    exact (reduces ..).mp (((fast v h).thenDo (all_return b v)).thenDo (include_query b v _)).cost

theorem boards : CompletePH GridCode.uniform := by
  refine ⟨(normalized ..).mp (pre_small false GridCode.fast_uniform),?_⟩
  intro L h
  obtain ⟨p,h,Q,Γ,q,z,D,g⟩ := (normalized L).mpr h
  letI : DecidableEq Q := q
  letI : DecidableEq Γ := z
  obtain ⟨k,w⟩ := D.uniform false (d:=0) g h
  have f : Fast L GridCode.uniform :=
    ⟨_,GridCode.produce_cost D (uniform_prepare D false 0 k 0),GridCode.produce_ok D w⟩
  exact (reduces ..).mp f.cost

end AuditPolynomial
