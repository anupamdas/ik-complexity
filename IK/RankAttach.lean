import IK.RankEnd
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d : Nat} {s : A} {o : M.W} {l : Jobs} {B : K}

structure Embed (M : Model A) (B : K) where
  f : M.W → B.W
  mono : ∀ {x y}, M.le x y → B.le (f x) (f y)
  back : ∀ {x z}, B.le (f x) z → ∃ y, M.le x y ∧ f y = z
  val : ∀ p x, B.V (.data p) (f x) ↔ M.V p x

theorem Embed.ipc (e : Embed M B) {a : F A} (p : a.md = 0) (x : M.W) :
    (base B).sat a (e.f x) ↔ M.sat a x := by
  let rel : Span (base B) M :=
    ⟨fun z y => e.f y = z,by
      rintro _ y z rfl l; obtain ⟨u,t,r⟩ := e.back l; exact ⟨u,r,t⟩,by
      rintro _ y z rfl l; exact ⟨e.f z,rfl,e.mono l⟩⟩
  apply rel.preserve _ (show rel.rel (e.f x) x from rfl) p (fun _ t => t)
  rintro _ y rfl q _
  exact e.val q y

def le (M : Model A) (B : K) : M.W ⊕ B.W → M.W ⊕ B.W → Prop
 | .inl x,.inl y => M.le x y
 | .inr x,.inr y => B.le x y
 | _,_ => False
def rel (e : Embed (seed M m d s) B) : M.W ⊕ B.W → M.W ⊕ B.W → Prop
 | .inl x,.inr z => ∃ p, e.f (x,p) = z
 | .inr x,.inr z => B.R x z
 | _,_ => False
def valuation (M : Model A) (B : K) : Var A → M.W ⊕ B.W → Prop
 | .data a,.inl x => M.V a x
 | _,.inl _ => False
 | a,.inr x => B.V a x

def attach (e : Embed (seed M m d s) B) : K where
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
    · obtain ⟨p,rfl⟩ := r
      exact ⟨.inr (e.f (z,p)),⟨p,rfl⟩,e.mono ⟨t,(prefixOrder m d).refl p⟩⟩
    · obtain ⟨v,h,j⟩ := B.forth r t
      exact ⟨.inr v,h,j⟩
  back := by
    rintro (x|x) (y|y) (z|z) r t <;> simp only [le,rel] at r t <;> try contradiction
    · obtain ⟨p,rfl⟩ := r
      obtain ⟨⟨u,q⟩,h,k⟩ := e.back t
      exact ⟨.inl u,⟨q,k⟩,h.1⟩
    · obtain ⟨v,h,j⟩ := B.back r t
      exact ⟨.inr v,h,j⟩

def embedLeft (e : Embed (seed M m d s) B) : Embed M (attach e) where
  f := Sum.inl
  mono t := t
  back := by rintro x (y|y) h; exact ⟨y,h,rfl⟩; exact False.elim h
  val _ _ := Iff.rfl

theorem right (e : Embed (seed M m d s) B) (a : F (Var A)) (y : B.W) :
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

theorem left_step (e : Embed (seed M m d s) B)
    (b : B.sat (compile m d (inner d) start) (e.f (o,none)))
    (f : B.sat ((check m d l).rename Var.data) (e.f (o,none))) :
    (attach e).sat (compile m (d+1) l s) (.inl o) := by
  refine ⟨syn_iff.mpr ?_,?_,?_,?_⟩
  · rintro (x|x) t (y|y) r a _ <;> first | exact False.elim t | exact False.elim r | skip
    obtain ⟨p,rfl⟩ := r
    change M.V a x ↔ B.V (.data (up a)) _
    rw [e.val]; cases a <;> exact Iff.rfl
  · rintro (x|x) t q
    · have h := q (.inl x) (M.refl x) (.inr (e.f (x,none))) ⟨none,rfl⟩
      exact ((e.val start (x,none)).mp h).resolve_right (fun k => k rfl)
    · exact False.elim t
  · rintro (x|x) t q (y|y) j (z|z) r <;>
      first | exact False.elim t | exact False.elim j | exact False.elim r | skip
    obtain ⟨p,rfl⟩ := r
    exact (e.val (.mark .spent) (y,p)).mpr (M.mono (p:=s) j q)
  · rintro (x|x) t (y|y) r <;> first | exact False.elim t | exact False.elim r | skip
    obtain ⟨p,rfl⟩ := r
    have z : (prefixOrder m d).le none p := by cases p <;> trivial
    apply (right e _ _).mpr
    exact B.persist _ (e.mono (show (seed M m d s).le (o,none) (x,p) from ⟨t,z⟩)) ⟨b,f⟩

def embedZero (M : Model A) (s : A) : Embed M (product M s) where
  f x := (x,none)
  mono t := ⟨t,trivial⟩
  back := by
    rintro x ⟨y,_|p⟩ e
    · exact ⟨y,e.1,rfl⟩
    · exact False.elim e.2
  val _ _ := Iff.rfl

theorem realize (h : 0 < m) (q : Pure l) (g : Good M o m d s) (t : All m d l M o) :
    ∃ B : K, ∃ e : Embed M B, B.sat (compile m d l s) (e.f o) := by
  induction d generalizing M o s l with
  | zero =>
    refine ⟨_,embedZero M s,?_,Select.realize M s (zero_pure q m) o ((zero_iff h q).mpr t)⟩
    rw [rename_sat]
    have z : (sealZero m).md = 0 := by
      have r : (each (List.range m) (fun i =>
          disj (atom (A.pub (.bit i false))) (atom (.pub (.bit i true))))).md = 0 :=
        each_pure (fun _ _ => rfl)
      unfold sealZero all on Samples.allOf
      simp [md,r,I,Z,top]
    exact ((embedZero M s).ipc z o).mpr (sealed_iff.mpr g.total)
  | succ d ih =>
    obtain ⟨B,e,b⟩ := ih (inner_pure d) ((inherited g).restrict (Nat.le_succ d)) (seed_ready h g)
    refine ⟨_,embedLeft e,left_step e b ?_⟩
    rw [rename_sat]
    exact (e.ipc (check_pure q m d) (o,none)).mpr (seed_check h q g t)
end IK.Rank
