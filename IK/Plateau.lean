import IK.Unrolling
/-! All IK stages stabilise at the maximum stock depth. The argument
does not require a support condition on the implementation of Pitts. -/
namespace IK.IPC
open F Round
variable {α : Type}

open Classical in
noncomputable def repaired (S : List (F α)) (N : Model (F α)) : Model (F α) :=
  { N with
    V := fun p => if p ∈ S ∧ 0 < p.md ∧ (∃ a, p = box a ∨ p = dia a)
      then (strip N).sat p else N.V p
    mono := by
      intro p x y l
      split
      · exact (strip N).persist p l
      · exact N.mono l }

theorem fixed_sharp {S : List (F α)} (N : Model (F α)) (a : F α)
    (ha : a.subs ⊆ S) (x : N.W) :
    (repaired S N).sat (sharp a) x ↔ (strip N).sat a x := by
  induction a generalizing x with
  | bot => exact Iff.rfl
  | atom p => simp [repaired,strip,sharp,Model.sat,F.md]
  | box a | dia a =>
    have m := ha (mem_subs _)
    simp [repaired,sharp,Model.sat,m,F.md]
  | conj a b i j | disj a b i j | impl a b i j =>
    have u := i (by intro c m; apply ha; simp [subs,m])
    have v := j (by intro c m; apply ha; simp [subs,m])
    first
    | exact and_congr (u x) (v x)
    | exact or_congr (u x) (v x)
    | exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (u y) (v y))

theorem repaired_delta {S : List (F α)} (N : Model (F α))
    (cl : ∀ a ∈ S, a.subs ⊆ S) (x : N.W) :
    (repaired S N).sat (delta false S) x := by
  apply (meet_sat ..).mpr
  intro u m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  have g := fixed_sharp N a (cl a t)
  cases a with
  | box a =>
    have k := fixed_sharp (S:=S) N a (by
      intro c e; apply cl _ t; simp [subs,e])
    refine ⟨⟨?_,?_⟩,(repaired S N).always⟩
    · exact fun y _ b v l z r => (k z).mpr ((g y).mp b v l z r)
    · exact fun y _ b => (g y).mpr (fun v l z r => (k z).mp (b v l z r))
  | dia a =>
    have k := fixed_sharp (S:=S) N a (by
      intro c e; apply cl _ t; simp [subs,e])
    refine ⟨⟨?_,?_⟩,(repaired S N).always⟩
    · intro y _ b
      obtain ⟨z,r,h⟩ := (g y).mp b
      exact ⟨z,r,(k z).mpr h⟩
    · rintro y l ⟨z,r,h⟩
      exact (g y).mpr ⟨z,r,(k z).mp h⟩
  | _ => exact (repaired S N).always

theorem plateau (P : Pitts (F α)) (S : List (F α)) (cl : ∀ a ∈ S, a.subs ⊆ S)
    (r : Nat) (bound : ∀ a ∈ S, a.md ≤ r) (k : Nat) :
    Ent (E P false S r) (E P false S k) := by
  apply (unroll P false S _ (E_md P false S k) r).mpr
  intro N _ _ w _ h
  have agree (x) (l : N.le w x) (p : F α) :
      (repaired S N).V p x ↔ N.V p x := by
    simp only [repaired]
    split
    · next q =>
      obtain ⟨m,_,a,rfl|rfl⟩ := q
      · exact (accurate _ (cl _ m) N r x (N.persist _ l h) (bound _ m)).symm
      · exact (accurate _ (cl _ m) N r x (N.persist _ l h) (bound _ m)).symm
    · exact Iff.rfl
  have z (x : N.W) : (repaired S N).sat (theta (delta false S) k) x := by
    induction k generalizing x with
    | zero => exact (repaired S N).always
    | succ k ih => exact ⟨repaired_delta N cl x,fun _ _ y _ => ih y⟩
  have e := ipc_transfer (repaired S N) N (fun x y => x = y ∧ N.le w y) id
    (by rintro x _ u ⟨rfl,l⟩ p; exact ⟨u,⟨rfl,N.trans l p⟩,p⟩)
    (by rintro x _ u ⟨rfl,l⟩ p; exact ⟨u,⟨rfl,N.trans l p⟩,p⟩)
    (by rintro x _ ⟨rfl,l⟩ p; exact agree _ l p)
    _ (E_md P false S k) (x:=w) (y:=w) ⟨rfl,N.refl _⟩
  rw [rename_id] at e
  exact e.mp (theta_E P k (z w))
end IK.IPC
