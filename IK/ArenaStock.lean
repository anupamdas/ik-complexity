import IK.ArenaCheck
import IK.MatrixPack
/-! Closure under subformulas of the stock of decodable offsets.
The certificate may check extra formulas beginning inside earlier
tokens. There are still at most as many stock entries as input bits. -/
namespace IK.Arena
open F Resource Resource.Input Resource.Stack Resource.Scan Diagram Profiles
variable {w s t : Word} {n i j l d k r x y : Nat} {a b : Formula}

def stock (w : Word) : List Formula :=
  (List.range w.length).filterMap fun i => canonical (partAt w i)

theorem stock_length (w : Word) : (stock w).length ≤ w.length := by
  simpa only [List.length_range] using
    (List.length_filterMap_le (f:=fun i => canonical (partAt w i)) (l:=List.range w.length))

theorem mem_stock : a ∈ stock w ↔ ∃ i, Matrix.At w i a := by
  constructor
  · intro h
    obtain ⟨i,_,u⟩ := List.mem_filterMap.mp h
    have e : bits a = partAt w i := (canonical_iff ..).mp u
    exact ⟨i,after (w.drop i),by rw [e,partAt,first,after,List.take_append_drop]⟩
  · rintro ⟨i,h⟩
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr h.lt,(canonical_iff ..).mpr h.part.symm⟩

theorem closed (w : Word) : Stock (stock w) := by
  intro a m
  induction a with
  | atom | bot => intro b t; simp [subs] at t; exact t.symm ▸ m
  | conj a b u v | disj a b u v | impl a b u v =>
    obtain ⟨i,t,e⟩ := mem_stock.mp m
    simp only [Input.bits,List.cons_append,List.append_assoc] at e
    have q := child_at e
    have p : a ∈ stock w := mem_stock.mpr ⟨_,_,q⟩
    have g : b ∈ stock w := mem_stock.mpr ⟨_,_,sibling_at q⟩
    intro c h
    simp [subs] at h
    rcases h with rfl|z|z
    · exact m
    · exact u p z
    · exact v g z
  | box a u | dia a u =>
    obtain ⟨i,t,e⟩ := mem_stock.mp m
    simp only [Input.bits,List.cons_append] at e
    have p : a ∈ stock w := mem_stock.mpr ⟨_,_,child_at e⟩
    intro c h
    rcases List.mem_cons.mp h with rfl|z
    · exact m
    · exact u p z

theorem relevant_at (h : Matrix.At w i a) :
    relevant w r i ↔ a.md ≤ r := by
  rw [relevant,within,check_spec,h.part]
  simp [canonical_iff,Input.unique]

theorem within_at (a : Formula) (d : Nat) :
    within d (bits a) ≠ [] ↔ a.md ≤ d := by
  rw [within,check_spec]
  simp [canonical_iff,Input.unique]

abbrev Pad (w : Word) (n d : Nat) := tower (w.length+3) d ≤ n

theorem Pad.slots (h : Pad w n d) : Diagram.slots (stock w).length d ≤ n :=
  Nat.le_trans (basic _ _).1 (Nat.le_trans
    (Resource.tower_mono (Nat.add_le_add_right (stock_length _) 3) _) h)

theorem Pad.height (h : Pad w n d) : heightCap (stock w).length d + 1 ≤ n :=
  Nat.le_trans (basic _ _).2.1 (Nat.le_trans
    (Resource.tower_mono (Nat.add_le_add_right (stock_length _) 3) _) h)

theorem Pad.room (h : Pad w n d) : w.length+3 ≤ n :=
  Nat.le_trans (Resource.floor _ _) h

theorem Pad.siblings (h : Pad w n d) (u : r < d) : cards (stock w).length r ≤ n := by
  have t := cards_bound (stock w).length r
  have j := Resource.tower_mono (show (stock w).length+2 ≤ w.length+3 from
    by have := stock_length w; omega) (r+1)
  have f := Resource.level_mono (w.length+3) (show r+1 ≤ d from u)
  exact Nat.le_trans (by omega : cards (stock w).length r ≤ tower (w.length+3) d) h

theorem cap_ge (n l : Nat) : n ≤ cap n l := by
  cases l with
  | zero => exact Nat.le_refl _
  | succ => rw [cap]; omega

theorem cap_mono (h : l ≤ d) (n : Nat) : cap n l ≤ cap n d := by
  by_cases e : n = 0
  · subst n
    cases l <;> simp [cap]
  induction h with
  | refl => exact Nat.le_refl _
  | @step d _ ih =>
    rw [cap]
    have t := Nat.mul_le_mul_left (cap n d) (show 1 ≤ n by omega)
    rw [Nat.mul_one] at t
    omega

theorem node_lt (h : x < cap n l) (q : j < n) : node n x j < cap n (l+1) := by
  have t := Nat.mul_le_mul_right n (show x+1 ≤ cap n l from h)
  rw [cap,node]
  omega

theorem arc.parent {p q : Nat} (h : arc n s p x) (g : arc n s q x) : p = q := by
  obtain ⟨i,u,rfl,_⟩ := h
  obtain ⟨j,v,e,_⟩ := g
  exact Nat.succ.inj (Matrix.stride u v e).1

theorem reach.lt (h : reach n s l x) : x < cap n l := by
  cases l with
  | zero => exact h.1
  | succ l =>
    obtain ⟨p,h,_,i,u,rfl,_⟩ := h
    exact node_lt h u

theorem query_lt (q : l ≤ d) (h : x < cap n l) (u : i < n) :
    query n d l x i < questions n d := by
  have z := cap_mono q n
  have t := Nat.mul_le_mul_right (cap n d) (show l+1 ≤ d+1 by omega)
  rw [Nat.succ_mul] at t
  have v := Nat.mul_le_mul_right n (show l*cap n d+x+1 ≤ (d+1)*cap n d by omega)
  rw [Nat.succ_mul] at v
  unfold query questions
  omega

theorem query_inj {p q : Nat} (a : l ≤ d) (b : p ≤ d) (h : x < cap n l)
    (u : i < n) (g : q < cap n p) (v : j < n)
    (e : query n d l x i = query n d p q j) : l = p ∧ x = q ∧ i = j := by
  obtain ⟨f,rfl⟩ := Matrix.stride u v e
  have t := Matrix.stride (Nat.lt_of_lt_of_le h (cap_mono a n))
    (Nat.lt_of_lt_of_le g (cap_mono b n)) f
  exact ⟨t.1,t.2,rfl⟩

end IK.Arena
