import IK.MatrixPack
/-! Correctness of local checks on a serialized model, in both
directions of the bounded quantification over padded world indices. -/
namespace IK.Matrix
open F Resource Resource.Input Resource.Stack Resource.Scan
variable {w : Word} {n i j k x y : Nat} {a b : Formula} {M : Model Nat}

namespace Cover
variable (c : Cover n M)

theorem ordered (w : Word) : Matrix.ordered n (c.code w) := by
  constructor
  · intro x u
    exact (c.order u u).mpr (M.refl _)
  · intro x u y v z g t f
    exact (c.order u g).mpr (M.trans ((c.order u v).mp t) ((c.order v g).mp f))

theorem zig (w : Word) : Matrix.zig n (c.code w) := by
  intro x a y b u d e l
  obtain ⟨z,t,g⟩ := M.forth ((c.link a b).mp e) ((c.order a d).mp l)
  obtain ⟨v,h,rfl⟩ := c.full z
  exact ⟨v,h,(c.link d h).mpr t,(c.order b h).mpr g⟩

theorem zag (w : Word) : Matrix.zag n (c.code w) := by
  intro x a y b v d e l
  obtain ⟨z,t,g⟩ := M.back ((c.link a b).mp e) ((c.order b d).mp l)
  obtain ⟨u,h,rfl⟩ := c.full z
  exact ⟨u,h,(c.link h d).mpr t,(c.order a h).mpr g⟩

theorem persistent (h : w.length ≤ n) : Matrix.persistent w n (c.code w) := by
  intro i _ g x u y v l e
  obtain ⟨a,t⟩ := (offset_spec w i).mp g
  have p : At w i a := t
  exact (c.truth h p v).mpr (M.persist a ((c.order u v).mp l) ((c.truth h p u).mp e))

theorem consistent (h : w.length ≤ n) : Matrix.consistent w n (c.code w) := by
  intro i _ g j _ f e x u v
  obtain ⟨a,t⟩ := (offset_spec w i).mp g
  obtain ⟨b,r⟩ := (offset_spec w j).mp f
  have p : At w i a := t
  have q : At w j b := r
  obtain rfl := Input.unique.mp (p.part.symm.trans (e.trans q.part))
  exact (c.truth h q u).mpr ((c.truth h p u).mp v)

theorem imp (h : w.length ≤ n) (u : x < n) (p : At w i a) (q : At w j b) :
    M.sat (impl a b) (c.pt x) ↔
      ∀ y, y < n → le n (c.code w) x y →
        val n (c.code w) i y → val n (c.code w) j y := by
  constructor
  · intro t y v l g
    exact (c.truth h q v).mpr (t _ ((c.order u v).mp l) ((c.truth h p v).mp g))
  · intro t z l g
    obtain ⟨y,v,rfl⟩ := c.full z
    exact (c.truth h q v).mp (t y v ((c.order u v).mpr l) ((c.truth h p v).mpr g))

theorem all (h : w.length ≤ n) (u : x < n) (p : At w i a) :
    M.sat (box a) (c.pt x) ↔
      ∀ y, y < n → le n (c.code w) x y →
      ∀ z, z < n → edge n (c.code w) y z → val n (c.code w) i z := by
  constructor
  · intro t y v l z k e
    exact (c.truth h p k).mpr (t _ ((c.order u v).mp l) _ ((c.link v k).mp e))
  · intro t a l b e
    obtain ⟨y,v,rfl⟩ := c.full a
    obtain ⟨z,k,rfl⟩ := c.full b
    exact (c.truth h p k).mp (t y v ((c.order u v).mpr l) z k ((c.link v k).mpr e))

theorem some (h : w.length ≤ n) (u : x < n) (p : At w i a) :
    M.sat (dia a) (c.pt x) ↔
      ∃ z, z < n ∧ edge n (c.code w) x z ∧ val n (c.code w) i z := by
  constructor
  · rintro ⟨y,e,g⟩
    obtain ⟨z,v,rfl⟩ := c.full y
    exact ⟨z,v,(c.link u v).mpr e,(c.truth h p v).mpr g⟩
  · rintro ⟨z,v,e,g⟩
    exact ⟨_,(c.link u v).mp e,(c.truth h p v).mp g⟩

theorem equations (h : w.length ≤ n) : Matrix.equations w n (c.code w) := by
  intro i _ g x u
  obtain ⟨a,t,k⟩ := (offset_spec w i).mp g
  have p : At w i a := ⟨t,k⟩
  have r := c.truth h p u
  cases a with
  | atom => simp [row,tagAt,k,bits]
  | bot =>
    simp [row,tagAt,k,bits]
    exact fun f => r.mp f
  | conj a b | disj a b | impl a b =>
    simp only [bits,List.cons_append,List.append_assoc] at k
    have d := child_at k
    have p : At w (child i) a := ⟨_,d⟩
    have q : At w (sibling w i) b := ⟨_,sibling_at d⟩
    simp [row,tagAt,k]
    first
    | exact r.trans (and_congr (c.truth h p u).symm (c.truth h q u).symm)
    | exact r.trans (or_congr (c.truth h p u).symm (c.truth h q u).symm)
    | exact r.trans (c.imp h u p q)
  | box a | dia a =>
    simp only [bits,List.cons_append] at k
    have p : At w (child i) a := ⟨_,child_at k⟩
    simp [row,tagAt,k]
    first
    | exact r.trans (c.all h u p)
    | exact r.trans (c.some h u p)

theorem good (h : (bits a).length ≤ n) (x : M.W) (t : ¬ M.sat a x) :
    Matrix.good (bits a) n (c.code (bits a)) := by
  obtain ⟨i,u,rfl⟩ := c.full x
  exact ⟨(well_spec _).mpr ⟨a,rfl⟩,c.ordered _,c.zig _,c.zag _,c.persistent h,
    c.consistent h,c.equations h,i,u,mt (c.truth h (at_zero _) u).mp t⟩

end Cover

def limit (m : Nat) := Profiles.tower (m+3) (m+1)

theorem counter_iff (w : Word) (n : Nat) (pad : limit w.length ≤ n) :
    (∃ s : Word, s.length = width n ∧ good w n s) ↔ Input.Language false w := by
  constructor
  · rintro ⟨s,_,g⟩
    exact g.sound
  · rintro ⟨a,rfl,b⟩
    have bad : ¬ Valid .k a := mt b.mp Bool.false_ne_true
    obtain ⟨M,u,x,h⟩ := Profiles.finite_model (fun _ z => z) (table_depth a) bad
    have t : a.subs.length ≤ (bits a).length := by rw [sub_count]; exact size a
    obtain ⟨c⟩ := cover u (Nat.le_trans (Resource.tower_mono (Nat.add_le_add_right t 3) _) pad) x
    have y : (bits a).length ≤ n := Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Resource.floor _ _) pad)
    exact ⟨_,c.length _,c.good y x h⟩

theorem valid_iff (w : Word) (n : Nat) (pad : limit w.length ≤ n) :
    (Scan.well w ≠ [] ∧ ¬ ∃ s : Word, s.length = width n ∧ good w n s) ↔ Input.Language true w := by
  rw [counter_iff w n pad,well_spec]
  constructor
  · rintro ⟨⟨a,rfl⟩,g⟩
    exact ⟨a,rfl,iff_of_true (Classical.byContradiction fun t =>
      g ⟨a,rfl,iff_of_false t Bool.false_ne_true⟩) rfl⟩
  · rintro ⟨a,rfl,h⟩
    refine ⟨⟨a,rfl⟩,?_⟩
    rintro ⟨b,u,v⟩
    obtain rfl := Input.unique.mp u
    exact Bool.false_ne_true (v.mp (h.mpr rfl))

end IK.Matrix
