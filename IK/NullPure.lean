import IK.SpaceIK
/-!
The binary depth-zero fragment has the same language in the three
frame classes. The replacement accessibility relation is equality.
-/
namespace IK.Zero
open Resource
variable {α : Type}

def identityModel (M : Model α) : Model α :=
  { M with
    R := Eq
    forth := by rintro x _ u rfl e; exact ⟨_,rfl,e⟩
    back := by rintro x _ u rfl e; exact ⟨_,rfl,e⟩ }

theorem depth_zero (J : Logic) (a : F α) (h : a.md ≤ 0) : Valid J a ↔ Valid .k a := by
  refine ⟨?_,fun g => weaken g⟩
  intro g M _ x
  have t : Fits J (identityModel M) := by
    cases J
    · trivial
    · exact fun _ _ _ a b => Eq.trans a b
    · exact ⟨fun _ _ _ a b => Eq.trans a b,fun _ => rfl⟩
  have u := ipc_transfer (identityModel M) M (fun v i => v = i) id
    (by rintro v _ v' rfl e; exact ⟨_,rfl,e⟩)
    (by rintro v _ v' rfl e; exact ⟨_,rfl,e⟩)
    (by rintro v _ rfl p; exact Iff.rfl) a (by omega) (x:=x) rfl
  rw [IPC.rename_id] at u
  exact u.mp (g _ t x)

theorem pure_target (J : Logic) (v) : Writer.Target J v 0 = Input.Fragment v 0 := by
  funext w
  apply propext
  constructor
  · rintro ⟨a,rfl,z,h⟩
    exact ⟨a,rfl,z,(depth_zero J a z).symm.trans h⟩
  · rintro ⟨a,rfl,z,h⟩
    exact ⟨a,rfl,z,(depth_zero J a z).trans h⟩

theorem pure_space (J : Logic) (v) : ExponentialSpace 0 (Writer.Target J v 0) := by
  rw [pure_target]; exact Arena.Program.fragment_space _ _
end IK.Zero
