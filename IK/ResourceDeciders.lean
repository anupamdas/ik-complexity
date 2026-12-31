import IK.ResourceCompiled
/-!
Conversions between the standard deterministic machine classes and
verification that the transducer convention limits output length.
The complement operation exchanges the two stopping outcomes only.
-/
namespace IK.Resource
open Machine Stack Profiles
variable {Q σ : Type} {L : Binary} {d : Nat} {S T : Nat → Nat}
namespace Device
variable (D : Device Q σ)
def flip : Device Q σ := {D with stop := fun q => (D.stop q).map Bool.not}

variable {D} {s t b w}
theorem Trace.flip (e : D.Trace w s t b) : D.flip.Trace w s t (!b) := by
  refine ⟨e.safe,?_,?_⟩
  · intro j h
    change (D.stop (D.run w j).state).map Bool.not = none
    rw [e.pending j h]; rfl
  · change (D.stop (D.run w t).state).map Bool.not = some (!b)
    rw [e.answer]; rfl

theorem travel (D : Device Q σ) (w : Word) (t) : (D.run w t).head ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    unfold run at *
    rw [TM.run,TM.after]
    simp only
    cases (D.raw.act (D.raw.run (D.start w) t) false).way <;> simp [shift] <;> omega

theorem Trace.tight (e : D.Trace w s t b) : D.Trace w t t b := by
  refine ⟨?_,e.pending,e.answer⟩
  intro i h
  have g := e.safe _ h
  change room (s+1) (D.run w i).head (D.raw.act (D.run w i) false).way at g
  change room (t+1) (D.run w i).head (D.raw.act (D.run w i) false).way
  have a := D.travel w i
  cases z : (D.raw.act (D.run w i) false).way <;> simp [room,z] at * <;> omega

def ending (D : Device Q σ) := {D.raw with accepting := fun q => (D.stop q).isSome}

theorem agrees (D : Device Q σ) (w : Word) (i) :
    D.ending.run (D.start w) i = D.run w i := by
  unfold run
  induction i with
  | zero => rfl
  | succ i ih => rw [TM.run,ih]; rfl

theorem Trace.time (e : D.Trace w s t b) : t + 1 ≤ 2^(D.raw.alphabet.length * (s+1)) := by
  apply D.ending.hit_bound (c:=D.start w) (s:=s+1) (t:=t) (Nat.succ_pos _)
  · intro i h; rw [agrees]; exact e.safe i h
  · rw [agrees]; change (D.stop (D.run w t).state).isSome = true
    rw [e.answer]; rfl
  · intro i h; rw [agrees]; change ¬ (D.stop (D.run w i).state).isSome = true
    rw [e.pending i h]; exact Bool.false_ne_true
end Device

theorem ExponentialSpace.complement (h : ExponentialSpace d L) :
    ExponentialSpace d (fun w => ¬L w) := by
  obtain ⟨p,g,Q,σ,a,b,D,u⟩ := h
  refine ⟨p,g,Q,σ,a,b,D.flip,fun w => ?_⟩
  obtain ⟨t,c,e,r⟩ := u w
  exact ⟨t,_,e.flip,by simp only [← r]; cases c <;> simp⟩

theorem TowerTime.complement (h : TowerTime L) : TowerTime (fun w => ¬L w) := by
  obtain ⟨k,p,g,Q,σ,a,b,D,u⟩ := h
  refine ⟨k,p,g,Q,σ,a,b,D.flip,fun w => ?_⟩
  obtain ⟨s,t,c,e,l,r⟩ := u w
  exact ⟨s,t,_,e.flip,l,by simp only [← r]; cases c <;> simp⟩

theorem DTime.space (h : DTime L T) : DSpace L T := by
  obtain ⟨Q,σ,a,b,D,u⟩ := h
  refine ⟨Q,σ,a,b,D,fun w => ?_⟩
  obtain ⟨s,t,c,e,l,r⟩ := u w
  exact ⟨t,_,e.tight.resize l,r⟩

theorem DSpace.time (h : DSpace L S) : ∃ c, DTime L (fun n => 2^(c*(S n+1))) := by
  obtain ⟨Q,σ,a,b,D,u⟩ := h
  refine ⟨D.raw.alphabet.length,Q,σ,a,b,D,fun w => ?_⟩
  obtain ⟨t,c,e,r⟩ := u w
  exact ⟨_,t,c,e,Nat.le_of_lt e.time,r⟩

theorem ExponentialSpace.tower (h : ExponentialSpace d L) : TowerTime L := by
  obtain ⟨p,g,s⟩ := h
  obtain ⟨c,Q,σ,a,b,D,u⟩ := s.time
  have f : Bound d (fun n => Profiles.tower (p n) d) := ⟨p,g,fun _ => Nat.le_refl _⟩
  obtain ⟨q,v,r⟩ := (Bound.const d c).mul (f.add (Bound.const d 1))
  refine ⟨d,q,v,Q,σ,a,b,D,fun w => ?_⟩
  obtain ⟨z,t,x,e,l,y⟩ := u w
  refine ⟨z,t,x,e,Nat.le_trans l ?_,y⟩
  change 2^_ ≤ 2^(Profiles.tower 1 (Profiles.tower (q w.length) d))
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_trans (r _) (by
    have := tower_input (Profiles.tower (q w.length) d) 0
    exact this)

theorem OutputsIn.length {f} (h : OutputsIn f T) (w) :
    (f w).length ≤ w.length+T w.length+1 := by
  obtain ⟨Q,σ,D,track,b,u⟩ := h
  obtain ⟨s,t,v,e,g,_,r⟩ := u w
  let i := w.length+T w.length+1
  have y := D.raw.unchanged (c:=D.start w) (s:=t+1) (Nat.succ_pos _) e.tight.safe i (by unfold i; omega)
  have z : (D.run w t).tape i = D.raw.blank := by
    rw [Device.run,y,Device.start,TM.startAt]
    simp only [List.getElem?_eq_none (show (w.map D.code).length ≤ i by simp only [List.length_map,i]; omega)]
    rfl
  have a := r i
  rw [z,b] at a
  exact List.getElem?_eq_none_iff.mp a.symm

theorem TapeCost.size {i f} (h : TapeCost i f) :
    ∃ B, Bound i B ∧ ∀ w, (f w).length ≤ B w.length := by
  obtain ⟨t,g,u⟩ := h
  exact ⟨_,((Bound.base i).add g).add (Bound.const i 1),u.length⟩
end IK.Resource
