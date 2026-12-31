import IK.PrintBase
import IK.PrintRank
/-! Instrumented board compiler. Inputs m and d are charged in unary.
A table entry and a name have boundedly many word fields, using the
age representation for old names. Each stage is paid for once. -/
namespace IK.Print
open F Resource Rank.Board Tile
variable {γ : Type} [DecidableEq γ] (B : Square γ)

def compile (m : Nat) : Nat → Run (F Nat)
 | 0 =>
    let t := missing B
    let a := firstLayer B.tiles m t.out
    let p := number a.out
    ⟨p.out,m+1+t.steps+a.steps+p.steps⟩
 | d+1 =>
    let t := missing B
    let l := topTasks B d t.out
    let a := finish m d l.out
    let p := number a.out
    ⟨p.out,m+(d+1)+1+t.steps+l.steps+a.steps+p.steps⟩

def cost (n) := n+n+1+filterCost n+taskCost n+firstCost n+finishCost n+
  numberCost (allowance n)

theorem task_poly : Polynomial taskCost :=
  let c := Polynomial.const
  let t := (c 12).mul Polynomial.base
  (c 8).add (((c 64).add ((c 16).add (t.add (c 10)))).mul cap_poly)

theorem first_poly : Polynomial firstCost :=
  let c := Polynomial.const
  let f := Polynomial.base
  let u := f.add f
  let z := (c 2).mul f
  let p := (c 4).mul (z.mul z)
  ((((c 264).mul polynomial).add ((c 450).mul (u.add u))).add (c 550)).add
    ((c 64).mul ((p.add f).add (c 1)))

theorem number_poly {f : Nat → Nat} (h : Polynomial f) :
    Polynomial (fun n => numberCost (f n)) :=
  let c := Polynomial.const
  let v := (c 12).mul h
  v.add (((c 16).add ((v.add (c 2)).add (c 8))).mul h)

theorem cost_poly : Polynomial cost :=
  let f := Polynomial.base
  let p := ((((f.add f).add (Polynomial.const 1)).add filter_poly).add task_poly).add first_poly
  (p.add finish_poly).add (number_poly polynomial)

theorem compiled {m d n} (a : m ≤ n) (b : d ≤ n) (z : entries B ≤ n) :
    (compile B m d).out = compiler.emit B m d ∧
    (compile B m d).steps ≤ cost n := by
  have t : B.tiles.length ≤ n := by unfold entries at z; omega
  have i := filter_bound B z
  have u := upper B m d n a b t
  cases d with
  | zero =>
    rw [emit,Writer.number,Select.re_len] at u
    obtain ⟨e,g⟩ := first_spec B a t
    have r := number_bound u
    simp only [compile,missing_ok,e,number_ok,cost]
    exact ⟨rfl,by omega⟩
  | succ d =>
    rw [emit,Writer.number,Select.re_len] at u
    have w : mass (jobs B d) ≤ cap n := by
      apply Nat.le_trans (mass_cost B d); unfold cap
      with_reducible repeat' first | exact Nat.le_refl _ | exact t | apply Nat.add_le_add | apply Nat.mul_le_mul
    obtain ⟨p,q⟩ := tasks_bound B d t
    obtain ⟨e,g⟩ := finish_spec (jobs B d) a (show d ≤ n by omega) w
    have r := number_bound u
    simp only [compile,missing_ok,p,e,number_ok,cost]
    unfold sentence at r
    exact ⟨rfl,by omega⟩

theorem compiler_time (m d) :
    let n := m+d+entries B
    (compile B m d).out = compiler.emit B m d ∧
    (compile B m d).steps ≤ cost n ∧ (compile B m d).out.len ≤ allowance n := by
  obtain ⟨e,h⟩ := compiled B (m:=m) (d:=d) (n:=m+d+entries B) (by omega) (by omega) (by omega)
  refine ⟨e,h,?_⟩
  rw [e]; exact upper B _ _ _ (by omega) (by omega) (by unfold entries; omega)

theorem compiler_spec (m d) (a : 0 < m) :
    (compile B m d).out.md = d+1 ∧
    (¬Valid .k (compile B m d).out ↔ B.wins (Profiles.tower m d)) ∧
    (compile B m d).steps ≤ cost (m+d+entries B) := by
  obtain ⟨e,h,_⟩ := compiler_time B m d
  rw [e]
  have z := specification B (d:=d) a
  exact ⟨z.1,z.2,h⟩
end IK.Print
