import IK.ScanSlices
/-! Raw bit offsets for finite-model verification. An accepted suffix
prefix is usable without a separate occurrence table. The first
formula is unique and the two child positions are determined by it. -/
namespace IK.Resource.Scan
open F Input Stack Stack.Code

theorem well_spec (w : Word) : well w ≠ [] ↔ ∃ a : F Nat, w = Input.bits a := by
  rw [well_def]
  constructor
  · intro h
    cases t : canonical w with
    | none => simp [t] at h
    | some a => exact ⟨a,((canonical_iff ..).mp t).symm⟩
  · rintro ⟨a,rfl⟩
    rw [(canonical_iff ..).mpr rfl]; simp

theorem prefix_spec (w : Word) :
    well (first w) ≠ [] ↔ ∃ a : F Nat, ∃ t, w = Input.bits a ++ t := by
  rw [well_spec]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,after w,by rw [← h,first,after,List.take_append_drop]⟩
  · rintro ⟨a,t,rfl⟩
    exact ⟨a,first_on ..⟩

theorem offset_spec (w : Word) (i : Nat) :
    well (first (w.drop i)) ≠ [] ↔ ∃ a : F Nat, ∃ t, w.drop i = Input.bits a ++ t :=
  prefix_spec _

def tagAt (w : Word) (i : Nat) := (w.drop i).take 3
def partAt (w : Word) (i : Nat) := first (w.drop i)
def child (i : Nat) := i+3
def sibling (w : Word) (i : Nat) := child i + (partAt w (child i)).length

variable {d : Nat} {f g : Word → Word}
theorem tagAt_poly (h : Realizes d f) (p : Realizes d g) :
    Realizes d (fun w => tagAt (f w) (g w).length) :=
  (h.drop p).take (.const [true,true,true])
theorem partAt_poly (h : Realizes d f) (p : Realizes d g) :
    Realizes d (fun w => partAt (f w) (g w).length) :=
  (h.drop p).compose first_poly
theorem child_poly (p : Realizes d g) :
    Realizes d (fun w => ones (child (g w).length)) := by
  apply ((p.map (fun _ => true)).append (.const (ones 3))).congr
  intro w; rw [List.map_const']; exact ones_add _ _
theorem sibling_poly (h : Realizes d f) (p : Realizes d g) :
    Realizes d (fun w => ones (sibling (f w) (g w).length)) := by
  have t := child_poly p
  apply (t.append ((partAt_poly h t).map (fun _ => true))).congr
  intro w; rw [List.map_const',length_ones]; exact ones_add _ _

theorem child_at {w : Word} {i} {a b c : Bool} {s : Word}
    (h : w.drop i = a::b::c::s) : w.drop (child i) = s := by
  rw [child,← List.drop_drop,h]; rfl

theorem sibling_at {w : Word} {i} {a : F Nat} {s : Word}
    (h : w.drop (child i) = bits a ++ s) : w.drop (sibling w i) = s := by
  rw [sibling,partAt,h,first_on,← List.drop_drop,h,List.drop_left]
end IK.Resource.Scan
