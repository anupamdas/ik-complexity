import IK.EmitNames
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
@[simp] theorem ones_injective (i j) : ones i = ones j ↔ i = j :=
  ⟨fun h => by simpa using congrArg List.length h,fun h => congrArg ones h⟩
theorem signature_unique (a b) : signature a = signature b → a = b := by
  cases a <;> cases b <;> simp [signature] <;> (simp [and_comm]; exact fun a b => ⟨a,b⟩)
theorem label_unique (a b) : label a = label b → a = b := by
  induction a generalizing b with
  | pub p =>
    cases b with
    | pub q => cases p <;> cases q <;> simp [label] <;> (simp [and_comm]; exact fun a b => ⟨a,b⟩)
    | _ => cases p <;> simp [label]
  | mark a =>
    cases b with
    | pub q => cases q <;> simp [label]
    | _ => simp [label] <;> apply signature_unique
  | old a ih =>
    cases b with
    | pub q => cases q <;> simp [label]
    | _ => simp [label] <;> apply ih
theorem ident_unique {α} {c : α → Word} (h : ∀ a b, c a = c b → a = b) (a b) :
    ident c a = ident c b → a = b := by
  cases a <;> cases b <;> simp [ident] <;> first | apply h | (simp [and_comm]; exact fun a b => ⟨a,b⟩)

variable {X α : Type} {e : X → Word} {n i : X → Nat} {f : X → A}
def shiftName (w : Word) := if w.head? = some true then true::true::w else w
theorem shift_poly : Poly shiftName := by
  apply Realizes.cases (a:=fun b s => if b = some true then true::true::s else s) Realizes.identity
  intro b; split
  · exact (Realizes.identity.cons true).cons true
  · exact Realizes.identity

theorem W.up (p : W e (fun x => label (f x))) :
    W e (fun x => label (Rank.up (f x))) := by
  apply (p.map shift_poly).congr
  intro x; cases f x with
  | pub q => cases q <;> rfl
  | _ => rfl

theorem W.old (p : W e (fun x => label (f x))) :
    W e (fun x => label (.old (f x))) := (p.cons true).cons true

theorem slot (h : N e n) : W e (fun x => label (.pub (.slot (n x)))) :=
  ((W.cons h false).cons false).cons false
theorem dead (h : N e n) : W e (fun x => label (.pub (.dead (n x)))) :=
  ((W.cons h true).cons false).cons false
theorem pay (h : N e n) (b) : W e (fun x => label (.pub (.pay (n x) b))) :=
  (((W.cons h b).cons false).cons true).cons false
theorem bit (h : N e n) (b) : W e (fun x => label (.pub (.bit (n x) b))) :=
  (((W.cons h b).cons true).cons true).cons false
end IK.Emit
