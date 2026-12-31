import IK.TwoOrders
/-! Place the source next to the product witnessing its selector.
The two components have disjoint preorders. The cross edge forgets
the inner prefix and requires the initial phase. -/
namespace IK.Double
open Tile F Select IPC Carry
variable {m : Nat}
def track (x : Point free (size m)) (k : Nat) (v : Bool) :=
  labels (.bit k v) x

def upperVal : Flag Unit → X m → Prop
 | .start,x => x ≠ origin m
 | .spent,x => labels .spent x.1 ∨ x.2 ≠ none
 | .val u t,x => labels (.val u t) x.1 ∨ x.2 ≠ none
 | q,x => labels q x.1

theorem upperMono {x y : X m} (e : (Xord m).le x y) (q : Flag Unit) :
    upperVal q x → upperVal q y := by
  have step (a) : labels a x.1 → labels a y.1 := (tree free (size m)).mono e.1
  have f : x.2 ≠ none → y.2 ≠ none := fun h k => h ((fixed e h).trans k)
  cases q with
  | start => exact not_origin e
  | spent | val => exact Or.imp (step _) f
  | _ => exact step _

def payload (x : X m) (b : Bool) := ∃ i, x.2 = some i ∧ track x.1 i b
theorem payloadMono {x y : X m} (e : (Xord m).le x y) (b : Bool) :
    payload x b → payload y b := by
  rintro ⟨i,t,g⟩
  exact ⟨i,(fixed e (by rw [t]; simp)).symm.trans t,(tree free (size m)).mono e.1 g⟩

abbrev target (m) := product (seed m) Flag.start
abbrev Z (m) := X m ⊕ (target m).W
def src (x : X m) : Z m := .inl x
def dest (y : Y m) : Z m := .inr (y,none)
def basepoint (m) : Z m := src (origin m)
def opened (m) : Z m := dest (startY m)

def truth : A → Z m → Prop
 | .high q,.inl x => upperVal q x
 | .high q,.inr y => upperVal q y.1.1
 | .payload b,.inl x => payload x b
 | .payload b,.inr y => payload y.1.1 b
 | .low q,.inl x => valuation (seed m) Flag.start q ((x,none),none)
 | .low q,.inr y => (target m).V q y

def le : Z m → Z m → Prop
 | .inl x,.inl y => (Xord m).le x y
 | .inr x,.inr y => (target m).le x y
 | _,_ => False
def rel : Z m → Z m → Prop
 | .inl x,.inr y => x = y.1.1 ∧ y.2 = none
 | .inr x,.inr y => (target m).R x y
 | _,_ => False

def combined (m : Nat) : Model A where
  W := Z m
  le := le
  R := rel
  V := truth
  refl := by
    rintro (x|x); exact (Xord _).refl x; exact (target _).refl x
  trans := by
    rintro (x|x) (y|y) (z|z) e t <;> simp only [le] at * <;>
      first | contradiction | exact (Xord m).trans e t | exact (target m).trans e t
  mono := by
    rintro q (x|x) (y|y) e v <;> simp only [le] at e <;> try contradiction
    · cases q with
      | high a => exact upperMono e a v
      | payload b => exact payloadMono e b v
      | low a =>
        exact (target m).mono (p:=a) (x:=((x,none),none)) (y:=((y,none),none))
          ⟨⟨e,(Pord _).refl _⟩,trivial⟩ v
    · cases q with
      | high a => exact upperMono e.1.1 a v
      | payload b => exact payloadMono e.1.1 b v
      | low a => exact (target m).mono (p:=a) e v
  forth := by
    rintro (x|x) (y|y) (z|z) e t <;> simp only [le,rel] at e t <;> try contradiction
    · obtain ⟨rfl,g⟩ := e
      refine ⟨.inr ((z,y.1.2),none),⟨rfl,rfl⟩,⟨t,(Pord _).refl _⟩,?_⟩
      change extend y.2 none; rw [g]; trivial
    · obtain ⟨v,h,j⟩ := (target m).forth e t
      exact ⟨.inr v,h,j⟩
  back := by
    rintro (x|x) (y|y) (z|z) e t <;> simp only [le,rel] at e t <;> try contradiction
    · obtain ⟨rfl,g⟩ := e
      have b : extend y.2 z.2 := t.2
      rw [g] at b
      have c : z.2 = none := by cases h : z.2; rfl; rw [h] at b; contradiction
      exact ⟨.inl z.1.1,⟨rfl,c⟩,t.1.1⟩
    · obtain ⟨v,h,j⟩ := (target m).back e t
      exact ⟨.inr v,h,j⟩

theorem inside (a : F (Var (Flag Bool))) (y : (target m).W) :
    (lower (combined m)).sat a (.inr y) ↔ (target m).sat a y := by
  induction a generalizing y with
  | atom | bot => exact Iff.rfl
  | conj _ _ i j => exact and_congr (i _) (j _)
  | disj _ _ i j => exact or_congr (i _) (j _)
  | impl _ _ i j =>
    constructor
    · exact fun f z t v => (j z).mp (f (.inr z) t ((i z).mpr v))
    · rintro f (z|z) l v
      · exact False.elim l
      · exact (j z).mpr (f z l ((i z).mp v))
  | box _ i =>
    constructor
    · exact fun f z t u r => (i u).mp (f (.inr z) t (.inr u) r)
    · rintro f (z|z) t (u|u) r <;> first | exact False.elim t | exact False.elim r |
        exact (i u).mpr (f z t u r)
  | dia _ i =>
    constructor
    · rintro ⟨(z|z),r,v⟩
      · exact False.elim r
      · exact ⟨z,r,(i z).mp v⟩
    · rintro ⟨z,r,v⟩
      exact ⟨.inr z,r,(i z).mpr v⟩

theorem started (h : 0 < m) : (combined m).sat (run m) (opened m) := by
  rw [run,rename_sat]
  apply (inside _ (m:=m) (startY m,none)).mpr
  exact realize _ _ (pure_template _ _) _ ((instantiated h).mpr
    ((lowStage m).duties (strategy h)))

theorem crossed {x y : (combined m).W} (e : (combined m).le (basepoint m) x)
    (r : (combined m).R x y) : (combined m).le (opened m) y := by
  rcases x with (x|x) <;> rcases y with (y|y) <;> first | exact False.elim e | exact False.elim r | skip
  obtain ⟨rfl,g⟩ := r
  refine ⟨⟨e,?_⟩,?_⟩
  · change (Pord m).le none y.1.2; cases y.1.2 <;> trivial
  · change extend none y.2; rw [g]; trivial

theorem transfer (m) : (combined m).sat (copies m) (basepoint m) := by
  apply sync_iff.mpr
  rintro (x|x) e (y|y) r p u <;> first | exact False.elim e | exact False.elim r | skip
  obtain ⟨rfl,g⟩ := r
  simp only [shared,List.mem_append,List.mem_cons,List.mem_nil_iff,List.mem_map] at u
  rcases u with (b|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|z <;>
      first | exact Iff.rfl | contradiction
  · rcases y with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> exact Iff.rfl
  · rcases y with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> exact Iff.rfl
end IK.Double
