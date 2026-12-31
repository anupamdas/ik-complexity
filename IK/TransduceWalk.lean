import IK.TransduceQueue
/-! Correctness of preorder traversal, with a quadratic bound on every
intermediate configuration, including malformed inputs. -/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict

theorem pending_length (l : List Item) : l.length ≤ (l.flatMap visit).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    rw [List.flatMap_cons,visit_step,List.length_append,List.length_cons,List.length_cons]; omega

theorem pending_mem {p : Item} {l : List Item} (e : p ∈ l) : p ∈ l.flatMap visit :=
  List.mem_flatMap.mpr ⟨p,e,by rw [visit_step]; exact List.mem_cons_self⟩

theorem iteration (l r : List Item) (i : Nat) :
    ∃ a b, iter advance (state l r) i = state a b ∧
      b ++ a.flatMap visit = r ++ l.flatMap visit ∧
      (a.flatMap visit).length = (l.flatMap visit).length-i := by
  induction i generalizing l r with
  | zero => exact ⟨l,r,rfl,rfl,rfl⟩
  | succ i ih =>
    rw [iter]
    cases l with
    | nil =>
      rw [advance_nil]
      obtain ⟨a,b,t,h,z⟩ := ih [] r
      exact ⟨a,b,t,h,by simpa using z⟩
    | cons p l =>
      rw [advance_cons]
      obtain ⟨a,b,t,h,z⟩ := ih (children p++l) (r++[p])
      rw [List.flatMap_append,List.append_assoc,List.singleton_append] at h
      rw [List.flatMap_append] at z
      rw [List.flatMap_cons,visit_step,List.cons_append,List.length_cons]
      exact ⟨a,b,t,h,by omega⟩

def row (n : Nat) := 2*(2*n+n+1)+1
theorem records_size {n : Nat} (l : List Item)
    (e : ∀ p ∈ l, p.1 + (bits p.2).length ≤ n) :
    (records l).length ≤ l.length*row n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have u := ih (fun q g => e q (List.mem_cons_of_mem _ g))
    have z := e p List.mem_cons_self
    rw [records_cons,pair_length,record,pair_length,length_ones,List.length_cons,Nat.succ_mul l.length (row n)]
    unfold row at *; omega

def space (n : Nat) := 2*(n*row n)+n*row n+1
theorem bounded (w : Word) (n i : Nat) (e : w.length ≤ n) :
    (iter advance (beginScan w) i).length ≤ space n := by
  by_cases t : Scan.well w = []
  · rw [beginScan,if_pos t]
    have z (j) : iter advance (state [] []) j = state [] [] := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iter,advance_nil,ih]
    rw [z,state,pair_length,records_nil]
    unfold space; simp
  obtain ⟨a,rfl⟩ := (Scan.well_spec w).mp t
  rw [begin_on]
  obtain ⟨l,r,x,h,_⟩ := iteration [(0,a)] [] i
  have g : r ++ l.flatMap visit = trace 0 a := by simpa [visit] using h
  have z := congrArg List.length g
  rw [List.length_append,trace_length] at z
  have y := size a
  have u := pending_length l
  have k (p) (m : p ∈ r ++ l.flatMap visit) : p.1 + (bits p.2).length ≤ n := by
    rw [g] at m
    have := fits 0 a p m; omega
  have s := Nat.le_trans (records_size l (n:=n)
    (fun p m => k p (List.mem_append_right _ (pending_mem m))))
    (Nat.mul_le_mul_right _ (show l.length ≤ n by omega))
  have b := Nat.le_trans (records_size r (n:=n)
    (fun p m => k p (List.mem_append_left _ m)))
    (Nat.mul_le_mul_right _ (show r.length ≤ n by omega))
  rw [x,state,pair_length,space]; omega

def walk (w : Word) := right (iter advance (beginScan w) w.length)

theorem walk_poly : Poly walk := by
  have u : Bound 0 space := by
    unfold space row
    repeat' first | apply Bound.add | apply Bound.mul | exact Bound.base _ | exact Bound.const _ _
  exact (Realizes.iterate begin_poly Realizes.identity advance_poly u
    (fun w n j e _ => bounded w n j e)).snd

theorem walk_ok (a : Formula) : walk (bits a) = records (trace 0 a) := by
  rw [walk,begin_on]
  obtain ⟨l,r,t,h,v⟩ := iteration [(0,a)] [] (bits a).length
  have u := pending_length l
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,visit] at h v
  rw [trace_length] at v
  have z : l = [] := List.eq_nil_of_length_eq_zero (by have := size a; omega)
  subst l
  simp only [List.flatMap_nil,List.append_nil] at h
  rw [t,h,state,right_pair]
end IK.Resource.Transduce
