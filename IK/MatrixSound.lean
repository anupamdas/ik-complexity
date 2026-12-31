import IK.MatrixCheck
/-! Read any accepted table as a Fischer Servi model. Its truth rows
are correct at every decodable prefix, including ordinary occurrences. -/
namespace IK.Matrix
open F Resource Resource.Input Resource.Stack Resource.Scan
variable {w s : Word} {n i j : Nat} {a b : Formula}

def At (w : Word) (i : Nat) (a : Formula) := ∃ t, w.drop i = bits a ++ t

theorem At.part (h : At w i a) : partAt w i = bits a := by
  obtain ⟨t,g⟩ := h
  rw [partAt,g,first_on]

theorem At.begins (h : At w i a) : start w i := (offset_spec w i).mpr ⟨a,h⟩

theorem At.lt (h : At w i a) : i < w.length := by
  obtain ⟨t,g⟩ := h
  have v := congrArg List.length g
  rw [List.length_drop,List.length_append] at v
  have u := size a
  have p : 0 < a.len := by cases a <;> simp [len] <;> omega
  omega

theorem At.unique (h : At w i a) (g : At w i b) : a = b :=
  Input.unique.mp (h.part.symm.trans g.part)

theorem at_zero (a : Formula) : At (bits a) 0 a := ⟨[],by simp⟩

theorem good.ordered (g : good w n s) : Matrix.ordered n s := g.2.1
theorem good.zig (g : good w n s) : Matrix.zig n s := g.2.2.1
theorem good.zag (g : good w n s) : Matrix.zag n s := g.2.2.2.1
theorem good.persistent (g : good w n s) : Matrix.persistent w n s := g.2.2.2.2.1
theorem good.consistent (g : good w n s) : Matrix.consistent w n s := g.2.2.2.2.2.1
theorem good.equations (g : good w n s) : Matrix.equations w n s := g.2.2.2.2.2.2.1
theorem good.lost (g : good w n s) : ∃ x, x < n ∧ ¬ val n s 0 x := g.2.2.2.2.2.2.2

def good.readout (g : good w n s) : Model Nat where
  W := Fin n
  le x y := le n s x.val y.val
  R x y := edge n s x.val y.val
  V p x := ∃ i, At w i (atom p) ∧ val n s i x.val
  refl x := g.ordered.1 _ x.isLt
  trans := fun {x y z} => g.ordered.2 _ x.isLt _ y.isLt _ z.isLt
  forth := by
    intro x y u e l
    obtain ⟨v,h,r,t⟩ := g.zig _ x.isLt _ y.isLt _ u.isLt e l
    exact ⟨⟨v,h⟩,r,t⟩
  back := by
    intro x y v e l
    obtain ⟨u,h,r,t⟩ := g.zag _ x.isLt _ y.isLt _ v.isLt e l
    exact ⟨⟨u,h⟩,r,t⟩
  mono := by
    rintro p x y l ⟨i,h,r⟩
    exact ⟨i,h,g.persistent _ h.lt h.begins _ x.isLt _ y.isLt l r⟩

theorem good.truth (g : good w n s) (h : At w i a) (x : Fin n) :
    val n s i x.val ↔ g.readout.sat a x := by
  have row' := g.equations _ h.lt h.begins _ x.isLt
  induction a generalizing i x with
  | atom p =>
    constructor
    · exact fun t => ⟨_,h,t⟩
    · rintro ⟨j,e,t⟩
      exact g.consistent _ e.lt e.begins _ h.lt h.begins
        (e.part.trans h.part.symm) _ x.isLt t
  | bot =>
    obtain ⟨t,k⟩ := h
    simp [row,tagAt,k,bits] at row'
    exact iff_of_false row' id
  | conj a b l r | disj a b l r | impl a b l r =>
    obtain ⟨t,k⟩ := h
    simp only [bits,List.cons_append,List.append_assoc] at k
    have d := child_at k
    have p : At w (child i) a := ⟨_,d⟩
    have q : At w (sibling w i) b := ⟨_,sibling_at d⟩
    have u (y : Fin n) := l p y (g.equations _ p.lt p.begins _ y.isLt)
    have v (y : Fin n) := r q y (g.equations _ q.lt q.begins _ y.isLt)
    simp [row,tagAt,k] at row'
    first
    | exact row'.trans (and_congr (u x) (v x))
    | exact row'.trans (or_congr (u x) (v x))
    | refine row'.trans ⟨?_,?_⟩
      · intro t y e j
        exact (v y).mp (t y.val y.isLt e ((u y).mpr j))
      · intro t y hy e j
        exact (v ⟨y,hy⟩).mpr (t ⟨_,hy⟩ e ((u ⟨_,hy⟩).mp j))
  | box a l | dia a l =>
    obtain ⟨t,k⟩ := h
    simp only [bits,List.cons_append] at k
    have p : At w (child i) a := ⟨_,child_at k⟩
    have u (y : Fin n) := l p y (g.equations _ p.lt p.begins _ y.isLt)
    simp [row,tagAt,k] at row'
    first
    | exact row'.trans ⟨fun t y e z q => (u z).mp (t y.val y.isLt e z.val z.isLt q),
        fun t y hy e z hz q => (u ⟨_,hz⟩).mpr (t ⟨_,hy⟩ e ⟨_,hz⟩ q)⟩
    | refine row'.trans ⟨?_,?_⟩
      · rintro ⟨z,hz,q,t⟩
        exact ⟨⟨_,hz⟩,q,(u ⟨_,hz⟩).mp t⟩
      · rintro ⟨z,q,t⟩
        exact ⟨z.val,z.isLt,q,(u z).mpr t⟩

theorem good.sound (g : good w n s) : Input.Language false w := by
  obtain ⟨a,rfl⟩ := (well_spec _).mp g.1
  obtain ⟨x,l,q⟩ := g.lost
  exact ⟨a,rfl,iff_of_false (fun h => q ((g.truth (at_zero _) ⟨_,l⟩).mpr
    (h g.readout trivial _))) Bool.false_ne_true⟩

end IK.Matrix
