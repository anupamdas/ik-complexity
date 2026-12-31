import IK.GeneralCount
/-! Passage from the first plateau to completeness at every later budget. -/
namespace IK.Types
open F Polarity Profiles IPC Round
variable {α : Type} {S : List (F α)} {p c : F α}
  {P : Pitts (F α)} {r s : Nat}

theorem update_mono (h : Ent (E P true S r) (E P true S s)) :
    Ent (E P true S (r+1)) (E P true S (s+1)) := by
  have tr (M : Model (Both α)) (x : M.W) (g : M.sat (gate true S (E P true S r)) x) :
      M.sat (gate true S (E P true S s)) x :=
    ⟨g.1,(rename_sat M Sum.inr _ _).mpr (h (Y M) x ((rename_sat M Sum.inr _ _).mp g.2))⟩
  have m := gate_md true S (E_md P true S r)
  have n := gate_md true S (E_md P true S s)
  intro N y u
  refine ⟨h N y u.1,(meet_sat ..).mpr ?_⟩
  intro t k
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp k
  have e := E_get P true S u j
  cases a with
  | box a =>
    have g : Ent (U P S s a) (U P S r a) := by
      apply (P.adjU _ _ (boxTest_md m a) (P.umd _ (boxTest_md n a))).mpr
      intro M x v z l w
      exact (rename_sat M Sum.inr _ _).mpr
        (U_elim P n a M z ((X M).persist _ l v) (tr M z w))
    exact fun z l w => e z l (g N z w)
  | dia a =>
    have g : Ent (V P S r a) (V P S s a) := by
      apply (P.adjE _ _ (diaTest_md m a) (P.emd _ (diaTest_md n a))).mpr
      intro M x v
      exact V_intro P n a M x (tr M x v.1) ((rename_sat M Sum.inr _ _).mp v.2)
    exact fun z l w => g N z (e z l w)
  | _ => exact N.always

theorem permanent (h : Stable P S r) (s : Nat) : Ent (E P true S r) (E P true S s) := by
  induction s with
  | zero => exact fun N _ _ => N.always
  | succ s ih => exact fun N x g => update_mono ih N x (h N x g)

theorem plateau_test (h : Stable P S r) (k : r ≤ s) {a} (ha : a.subs ⊆ S) :
    Valid .k4 a ↔ Succeeds true S a s := by
  constructor
  · intro v
    obtain ⟨t,u⟩ := (eventual ha).mp v
    have e := (atomized P true S a t).mpr u
    exact (atomized P true S a s).mp (fun N x g => e N x (permanent h t N x (earlier k g)))
  · exact sound

theorem twenty_test (P : Pitts (F α)) (L : Lyndon S) (heads : Heads S [c,p])
    {a} (ha : a.subs ⊆ S) : Valid .k4 a ↔ Succeeds true S a 20 := by
  obtain ⟨_,u,h⟩ := twenty P L heads
  exact plateau_test h u ha
end IK.Types
