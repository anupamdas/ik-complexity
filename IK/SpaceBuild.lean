import IK.SpaceTrace
import IK.BinaryGuess
/-!
Function programs in deterministic space. Input and output have
independent registers. Running a program as a subroutine costs at most
its certified additional height above any occupied registers.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

structure SpaceBuild (f : Word → Word) (T : Nat → Nat) : Prop where
  length : ∀ {w : Word} {n}, w.length ≤ n → (f w).length ≤ T n
  code : ∀ i j m : Nat, i ≠ j → i < m → j < m → ∃ c : Op,
    ∀ s n B, Free s m → (s i).length ≤ n → short s B →
      Segment c s (B+T n) (set s j (f (s i) ++ s j))

def InSpace (d : Nat) (f : Word → Word) := ∃ T, Bound d T ∧ SpaceBuild f T
abbrev SP := InSpace 0
def SD (P : Word → Prop) := SP (fun w => flag (P w))

variable {f g : Word → Word} {T U : Nat → Nat} {d : Nat}

theorem Builds.space (a : Builds f T) : SpaceBuild f T := by
  refine ⟨fun p => a.output p,?_⟩
  intro i j m e l r
  obtain ⟨c,h⟩ := a _ _ _ e l r
  exact ⟨c,fun s n B u v w => (h s n u v).segment w (Nat.le_refl _)⟩

theorem Realizes.space (h : Realizes d f) : InSpace d f := by
  obtain ⟨T,u,g⟩ := h; exact ⟨T,u,g.space⟩
theorem PD.space {P} (h : PD P) : SD P := Realizes.space h

namespace SpaceBuild
theorem append (a : SpaceBuild f T) (b : SpaceBuild g U) :
    SpaceBuild (fun w => f w ++ g w) (fun n => U n + T n) := by
  refine ⟨?_,?_⟩
  · intro w n v
    have := a.length v; have := b.length v
    simp only [List.length_append]; omega
  intro i j m e l r
  obtain ⟨x,u⟩ := a.code _ _ _ e l r
  obtain ⟨y,v⟩ := b.code _ _ _ e l r
  refine ⟨.seq y x,fun s n B h t k => ?_⟩
  have p := v s n B h t k
  have z := (p.up (Nat.le_add_right _ (T n))).seq
    (u _ n _ (h.put r _) (by rwa [away e]) p.finish)
  simpa only [here,away e,overwrite,List.append_assoc,Nat.add_assoc] using z

theorem compose (a : SpaceBuild f T) (b : SpaceBuild g U) :
    SpaceBuild (fun w => g (f w)) (fun n => T n + U (T n) + (2*T n+1)) := by
  refine ⟨?_,?_⟩
  · intro w n v
    have := b.length (a.length v); omega
  intro i j m _ l r
  have x := Nat.ne_of_lt l
  have y := Nat.ne_of_lt r
  obtain ⟨p,h⟩ := a.code i m (m+1) x (by omega) (by omega)
  obtain ⟨q,z⟩ := b.code m j (m+1) (Ne.symm y) (by omega) (by omega)
  refine ⟨.seq (.seq p q) (clear m),fun s n B v t k => ?_⟩
  have u := v.weaken (Nat.le_succ m)
  have e := v m (Nat.le_refl _)
  have g := h s n B u t k
  rw [e,List.append_nil] at g
  have w := a.length t
  have L := z _ (T n) _ (u.put (Nat.lt_succ_self m) _) (by rwa [here]) g.finish
  let N := B + (T n + U (T n) + (2*T n+1))
  have J := (g.up (show _ ≤ N by unfold N; omega)).seq (L.up (by unfold N; omega))
  have K := J.seq ((erase _ m).segment L.finish (by rw [away (Ne.symm y),here]; unfold N; omega))
  simp only [away (Ne.symm y),away y,here,commute y,overwrite,restore s e] at K
  exact K

theorem inPlace (a : SpaceBuild f T) (i m) (l : i < m) :
    ∃ c : Op, ∀ s n B, Free s m → (s i).length ≤ n → short s B →
      Segment c s (B+inPlaceTime T n) (set s i (f (s i))) := by
  have x := Nat.ne_of_lt l
  obtain ⟨p,h⟩ := a.code i m (m+1) x (by omega) (by omega)
  refine ⟨.seq p (.seq (clear i) (move m i (m+1))),fun s n B v t k => ?_⟩
  have e := v m (Nat.le_refl _)
  have g := h s n B (v.weaken (Nat.le_succ m)) t k
  rw [e,List.append_nil] at g
  have z := a.length t
  have y : i ≠ m+1 := by omega
  have w := (erase (set s m (f (s i))) i).seq (move_run _ (Ne.symm x) (by omega) y
    (by simp [Ne.symm y,v (m+1) (Nat.le_succ _)]))
  simp only [away (Ne.symm x),away x,here,commute x,overwrite,List.append_nil,restore s e] at w
  exact (g.up (N:=B+inPlaceTime T n) (by unfold inPlaceTime; omega)).seq (w.segment g.finish (by unfold inPlaceTime; omega))
end SpaceBuild

namespace InSpace
theorem const (w : Word) : InSpace d (fun _ => w) := (Realizes.const w).space
theorem identity : InSpace d id := Realizes.identity.space
theorem congr (a : InSpace d f) (e : ∀ w, f w = g w) : InSpace d g := by
  rw [← funext e]; exact a
theorem append (a : InSpace d f) (b : InSpace d g) : InSpace d (fun w => f w ++ g w) := by
  obtain ⟨_,x,p⟩ := a; obtain ⟨_,y,q⟩ := b
  exact ⟨_,y.add x,p.append q⟩
theorem compose (a : InSpace d f) (b : SP g) : InSpace d (fun w => g (f w)) := by
  obtain ⟨T,x,p⟩ := a
  obtain ⟨U,⟨r,z,v⟩,q⟩ := b
  have u : Bound d (fun n => U (T n)) := (x.apply_poly z).mono (fun n => v _)
  exact ⟨_,(x.add u).add (((Bound.const d 2).mul x).add (Bound.const d 1)),p.compose q⟩
theorem fst (a : InSpace d f) : InSpace d (fun w => left (f w)) :=
  a.compose Realizes.identity.fst.space
theorem snd (a : InSpace d f) : InSpace d (fun w => right (f w)) :=
  a.compose Realizes.identity.snd.space
theorem pairOf (a : InSpace d f) (b : InSpace d g) : InSpace d (fun w => pair (f w) (g w)) :=
  ((a.compose (Realizes.identity.pairOf (Realizes.const [])).space).append b).congr
    (by intro w; simp [pair,frame])
theorem ifNil {h} (a : InSpace d f) (b : InSpace d g) (c : InSpace d h) :
    InSpace d (fun w => if f w = [] then g w else h w) := by
  have p : Poly id := Realizes.identity
  exact ((a.pairOf (b.pairOf c)).compose (p.fst.ifNil p.snd.fst p.snd.snd).space).congr
    (by intro w; simp)

theorem decides {L : Binary} (a : InSpace d f) (e : ∀ w, f w ≠ [] ↔ L w) :
    ExponentialSpace d L := by
  obtain ⟨T,x,p⟩ := a
  obtain ⟨c,h⟩ := p.inPlace 0 1 (by decide)
  obtain ⟨B,hB,u⟩ := (Bound.base d).add (inPlace_bound x)
  letI : DecidableEq (Letter c.Reg) := c.machine.test.decideLetter
  refine ⟨B,hB,_,_,inferInstance,inferInstance,c.machine.test.compile,fun w => ?_⟩
  have g : Free (init w) 1 := by intro i v; simp [init,show i ≠ 0 by omega]
  have z : short (init w) w.length := by intro i; unfold init; split <;> simp
  obtain ⟨_,r⟩ := (h _ _ _ g (z 0) z).complete
  obtain ⟨t,_,k,_⟩ := c.machine.test.simulate (c.machine.result r)
  refine ⟨t,_,k.resize (u _),?_⟩
  rw [show c.machine.input = c.slot 0 from rfl,Op.at_slot List.mem_cons_self,here]
  simp [init,e]
end InSpace

theorem SD.decides {P} (p : SD P) : ExponentialSpace 0 P :=
  InSpace.decides p (by intro w; simp)

theorem SD.padded {P} (p : SD P) {L : Binary} (a : Realizes d f)
    (e : ∀ w, P (f w) ↔ L w) : ExponentialSpace d L :=
  (a.space.compose p).decides (by intro w; simp [e])
end IK.Resource.Stack.Code
