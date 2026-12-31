import IK.ScanApplications
/-!
Prefix extraction. The parser is self-delimiting, so the first
accepted prefix is exactly the first complete subformula. On arbitrary
malformed words the search is still bounded by input length.
-/
namespace IK.Resource.Scan
open F Input Stack Stack.Code

theorem prefix_free {a b : Formula} {u v : Word} (e : bits a ++ u = bits b ++ v) :
    a = b ∧ u = v := by
  let i := max a.len b.len
  have t := parse a i u (Nat.le_max_left _ _)
  rw [e,parse b i v (Nat.le_max_right _ _),Option.some.injEq,Prod.mk.injEq] at t
  exact ⟨t.1.symm,t.2.symm⟩

theorem short_prefix (a : Formula) (s : Word) (i) (e : i < (bits a).length) :
    well ((bits a ++ s).take i) = [] := by
  rw [well_def]
  cases h : canonical ((bits a ++ s).take i) with
  | none => rfl
  | some b =>
    have u := (canonical_iff ..).mp h
    have q : bits b ++ (bits a ++ s).drop i = bits a ++ s := by
      rw [u,List.take_append_drop]
    obtain rfl := (prefix_free q).1
    have r := congrArg List.length u
    rw [List.length_take] at r
    omega

def grow (s t : Word) := if well (s.take t.length) = [] then true::t else t

theorem poly_grow : BinaryPoly grow :=
  ((Realizes.identity.fst.take Realizes.identity.snd).compose poly_well).ifNil
    (Realizes.identity.snd.cons true) Realizes.identity.snd

theorem grow_bound (w t : Word) (n) :
    (iter (grow w) t n).length ≤ t.length+n := by
  induction n generalizing t with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iter]
    have := ih (grow w t)
    have h : (grow w t).length ≤ t.length + 1 := by unfold grow; split <;> simp
    omega

def seek (w : Word) := iter (grow w) [] w.length

theorem seek_poly : Poly seek :=
  Realizes.paramIterate (.const []) .identity poly_grow (Bound.base 0) (by
    intro w n j e u
    have := grow_bound w [] j
    simp only [List.length_nil,Nat.zero_add,id] at *
    omega)

theorem grown (a : Formula) (s : Word) (n i : Nat) (e : i ≤ (bits a).length) :
    iter (grow (bits a ++ s)) (ones i) n = ones (min (i+n) (bits a).length) := by
  induction n generalizing i with
  | zero => rw [iter,Nat.add_zero,Nat.min_eq_left e]
  | succ n ih =>
    rw [iter]
    by_cases q : i = (bits a).length
    · have b : grow (bits a ++ s) (ones i) = ones i := by
        rw [grow,length_ones,q,List.take_left,well_def,(canonical_iff ..).mpr rfl]
        rfl
      rw [b,ih _ e,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    · have b : grow (bits a ++ s) (ones i) = ones (i+1) := by
        rw [grow,length_ones,short_prefix a s i (by omega)]
        simp [ones,List.replicate_succ]
      rw [b,ih _ (by omega),show i+1+n = i+(n+1) by omega]

theorem seek_eq (a : Formula) (s : Word) :
    seek (bits a ++ s) = ones (bits a).length := by
  have t := grown a s (bits a ++ s).length 0 (Nat.zero_le _)
  rw [Nat.zero_add,Nat.min_eq_right (by simp)] at t
  exact t

def first (w : Word) := w.take (seek w).length
def after (w : Word) := w.drop (seek w).length
theorem first_poly : Poly first := Realizes.identity.take seek_poly
theorem after_poly : Poly after := Realizes.identity.drop seek_poly
@[simp] theorem first_on (a s) : first (bits a ++ s) = bits a := by
  rw [first,seek_eq,length_ones,List.take_left]
@[simp] theorem after_on (a s) : after (bits a ++ s) = s := by
  rw [after,seek_eq,length_ones,List.drop_left]
end IK.Resource.Scan
