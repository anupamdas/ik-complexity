import IK.TowerBounds
/-!
Construct unary towers of variable height by a single finite bit
program. The height is itself computed on the input. The final time
estimate includes the call to an elementary-time predicate and the
single-tape simulation.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def TowerBuild (f : Word → Word) := ∃ T, Tall T ∧ Builds f T
namespace TowerBuild
variable {f g : Word → Word} {d : Nat}

theorem promote (h : Realizes d f) : TowerBuild f := by
  obtain ⟨_,u,x⟩ := h
  exact ⟨_,Tall.of_bound u,x⟩

theorem append (a : TowerBuild f) (b : TowerBuild g) : TowerBuild (fun w => f w ++ g w) := by
  obtain ⟨_,u,x⟩ := a; obtain ⟨_,v,y⟩ := b
  exact ⟨_,((Tall.const 1).add v).add u,x.append y⟩

theorem compose (a : TowerBuild f) (b : Realizes d g) : TowerBuild (fun w => g (f w)) := by
  obtain ⟨_,u,x⟩ := a; obtain ⟨_,v,y⟩ := b
  exact ⟨_,(((Tall.const 2).add u).add (u.post v)).add
    (((Tall.const 2).mul u).add (Tall.const 1)),x.compose y⟩

theorem congr (a : TowerBuild f) (e : ∀ w, f w = g w) : TowerBuild g := by
  rw [← funext e]; exact a

theorem decides {L : Binary} (a : TowerBuild f) (p : ∀ w, f w ≠ [] ↔ L w) : TowerTime L := by
  obtain ⟨_,u,x⟩ := a
  have g : (fun w => f w ≠ []) = L := funext (fun w => propext (p w))
  rw [← g]; exact x.inPlace.tower u.in_place

theorem pair_input (a : TowerBuild f) : TowerBuild (fun w => pair w (f w)) := by
  have p : Poly (fun w => frame w.length w) := frames (Unary.length 0) Realizes.identity
  exact ((promote p).append a).congr (by intro w; simp [pair,frame])
end TowerBuild

def exponent (w : Word) := ones (2^w.length)
theorem iterate_exp (n k : Nat) :
    iter exponent (ones n) k = ones (tower n k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iter,exponent,length_ones,ih]
    exact congrArg ones (Clock.shift n 1 k |>.trans
      (by rw [Nat.add_comm]))

theorem variable_tower {i j : Nat} {f g : Word → Word} (a : Realizes i f) (b : Realizes j g) :
    TowerBuild (fun w => ones (tower (f w).length (g w).length)) := by
  obtain ⟨T,e,x⟩ := a.map (fun _ => true)
  obtain ⟨U,h,y⟩ := b
  obtain ⟨V,u,z⟩ := (Unary.length 0).exp
  let A := fun n => tower (T n) (U n)
  have t : Tall A := Tall.height (e.lift (Nat.le_max_left i j)) (h.lift (Nat.le_max_right i j))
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
  have w := Tall.of_bound h
  have tall : Tall (foldTime T U A (inPlaceTime V)) :=
    ((((Tall.const 3).add (Tall.of_bound e)).add w).add
      ((w.mul ((t.post (inPlace_bound u)).add (Tall.const 1))).add (Tall.const 1))).add
        (((Tall.const 4).mul t).add (Tall.const 3))
  refine TowerBuild.congr ⟨_,tall,m⟩ (fun w => ?_)
  rw [via_fold,List.map_const']
  exact iterate_exp .. 

theorem variable_padding {d : Nat} {f : Word → Word} {L : Binary}
    {i j : Nat} {x y : Word → Word} (a : Realizes i x) (b : Realizes j y)
    (h : Realizes d f)
    (p : ∀ w, f (pair w (ones (tower (x w).length (y w).length))) ≠ [] ↔ L w) :
    TowerTime L :=
  (((variable_tower a b).pair_input).compose h).decides p

theorem pad_tower {L : Binary} {f : Word → Word} (h : Realizes 1 f)
    (p : ∀ w, f (pair w (ones (Profiles.tower (w.length+3) (w.length+1)))) ≠ [] ↔ L w) :
    TowerTime L := by
  have a : Poly (fun w => ones (w.length+3)) := (Unary.length 0).add (Unary.const 0 3)
  have b : Poly (fun w => ones (w.length+1)) := (Unary.length 0).add (Unary.const 0 1)
  apply variable_padding a b h
  simpa only [length_ones] using p
end IK.Resource.Stack.Code
