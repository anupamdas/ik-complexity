import IK.TwinModel
namespace IK.Rank
open Tile F Select IPC Carry
namespace Pair
variable {M : Model A} {m d : Nat} {s : A} {o : M.W} {l : Tasks} {B : K}
def rel (e : Embed (pairModel M m d s) B) : M.W ⊕ B.W → M.W ⊕ B.W → Prop
 | .inl x,.inr z => ∃ p q, e.f ((x,p),q) = z
 | .inr x,.inr z => B.R x z
 | _,_ => False
def attach (e : Embed (pairModel M m d s) B) : K where
  W := M.W ⊕ B.W
  le := le M B
  R := rel e
  V := valuation M B
  refl := by rintro (x|x); exact M.refl x; exact B.refl x
  trans := by
    rintro (x|x) (y|y) (z|z) l t <;> simp only [le] at * <;>
      first | contradiction | exact M.trans l t | exact B.trans l t
  mono := by
    rintro p (x|x) (y|y) l g <;> simp only [le] at l <;> try contradiction
    · cases p <;> first | exact M.mono l g | exact False.elim g
    · cases p <;> exact B.mono l g
  forth := by
    rintro (x|x) (y|y) (z|z) r t <;> simp only [le,rel] at r t <;> try contradiction
    · obtain ⟨p,q,rfl⟩ := r
      exact ⟨.inr (e.f ((z,p),q)),⟨p,q,rfl⟩,e.mono ⟨⟨t,(prefixOrder m d).refl p⟩,(prefixOrder m d).refl q⟩⟩
    · obtain ⟨v,h,j⟩ := B.forth r t
      exact ⟨.inr v,h,j⟩
  back := by
    rintro (x|x) (y|y) (z|z) r t <;> simp only [le,rel] at r t <;> try contradiction
    · obtain ⟨p,q,rfl⟩ := r
      obtain ⟨⟨⟨u,q⟩,w⟩,h,k⟩ := e.back t
      exact ⟨.inl u,⟨q,w,k⟩,h.1.1⟩
    · obtain ⟨v,h,j⟩ := B.back r t
      exact ⟨.inr v,h,j⟩

def embedLeft (e : Embed (pairModel M m d s) B) : Embed M (attach e) where
  f := Sum.inl
  mono t := t
  back := by rintro x (y|y) h; exact ⟨y,h,rfl⟩; exact False.elim h
  val _ _ := Iff.rfl

theorem right (e : Embed (pairModel M m d s) B) (a : F (Var A)) (y : B.W) :
    (attach e).sat a (.inr y) ↔ B.sat a y := by
  induction a generalizing y with
  | atom p => cases p <;> exact Iff.rfl
  | bot => exact Iff.rfl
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

theorem left (e : Embed (pairModel M m d s) B)
    (b : B.sat (compile m d (twin d) start) (e.f ((o,none),none)))
    (f : B.sat ((conj link (issued m d l)).rename Var.data) (e.f ((o,none),none))) :
    (attach e).sat (paired m d l s) (.inl o) := by
  have cp {x y} (t : (attach e).le (.inl o) x) (r : (attach e).R x y) (a : A) :
      (attach e).V (.data a) x ↔ (attach e).V (.data (up (up a))) y := by
    rcases x with (x|x) <;> rcases y with (y|y) <;>
      first | exact False.elim t | exact False.elim r | skip
    obtain ⟨p,q,rfl⟩ := r
    change M.V a x ↔ B.V (.data (up (up a))) _
    rw [e.val]; cases a <;> exact Iff.rfl
  refine ⟨each_sat.mpr ?_,?_,?_,?_⟩
  · intro a _
    refine ⟨fun x l h y k z r => (cp ((attach e).trans l k) r a).mp
      ((attach e).mono (p:=.data a) k h),?_⟩
    rintro x l ⟨y,r,g⟩; exact (cp l r a).mpr g
  · rintro (x|x) t q
    · have h := q (.inl x) (M.refl x) (.inr (e.f ((x,none),none))) ⟨none,none,rfl⟩
      have g := ((e.val start ((x,none),none)).mp h).resolve_right (fun k => k rfl)
      exact g.resolve_right (fun k => k rfl)
    · exact False.elim t
  · rintro (x|x) t q (y|y) j (z|z) r <;>
      first | exact False.elim t | exact False.elim j | exact False.elim r | skip
    obtain ⟨p,r,rfl⟩ := r
    exact (e.val (up (.mark .spent)) ((y,p),r)).mpr (M.mono (p:=s) j q)
  · rintro (x|x) t (y|y) r <;> first | exact False.elim t | exact False.elim r | skip
    obtain ⟨p,q,rfl⟩ := r
    have z (p) : (prefixOrder m d).le none p := by cases p <;> trivial
    apply (right e _ _).mpr
    exact B.persist _ (e.mono (show (pairModel M m d s).le ((o,none),none) ((x,p),q)
      from ⟨⟨t,z _⟩,z _⟩)) ⟨b,f⟩

theorem realize_pair (h : 0 < m) (q : Safe l) (g : Good M o m (d+1) s)
    (t : Both m d l M o) : ∃ B : K, ∃ e : Embed M B, B.sat (paired m d l s) (e.f o) := by
  obtain ⟨B,e,b⟩ := Rank.realize h (twin_pure d)
    ((inherited (inherited g)).restrict (Nat.le_succ d)) (pair_ready h g)
  refine ⟨_,embedLeft e,left e b ?_⟩
  rw [rename_sat]
  exact (e.ipc (a:=conj link (issued m d l)) (by rw [md,issued_pure q]; rfl) _).mpr (twin_check h q g t)
end Pair
end IK.Rank
