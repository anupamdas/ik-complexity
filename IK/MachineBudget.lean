import IK.MachineSolve
/-! Full DFS recurrence with no implicit memoisation. The visit
depth is exactly the number D of cells. -/
namespace IK.Machine.DFS
open Tile Tile.Square Resource Probe
variable {γ : Type} (B : Square γ) [DecidableEq γ]

def work (I D n : Nat) := (2*I+20)^n * (leaf I D+10)
def memory (I D n : Nat) := leaf I D + n*(I+10)

theorem bound (m D : Nat) (l : List Nat) (h : History γ) (v : l.length+h.length ≤ D) :
    (visit B m l h).ticks+10 ≤ work (input B) D l.length ∧
    (visit B m l h).peak ≤ memory (input B) D l.length := by
  induction l generalizing h with
  | nil =>
    have e := leaf_work B m D h (by simpa using v)
    simp only [visit,List.length_nil,work,memory,Nat.pow_zero,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    exact ⟨Nat.add_le_add_right (time e) _,space e⟩
  | cons i l ih =>
    let W := work (input B) D l.length
    let P := memory (input B) D l.length
    have g u a := ih ((i,u,a)::h) (by simp only [List.length_cons] at *; omega)
    have htime (u : Bool) : (Probe.some B.tiles (fun a =>
        hold 4 (visit B m l ((i,u,a)::h)))).ticks ≤ input B * W + 1 := by
      have t := some_time (l:=B.tiles)
        (f:=fun a => hold 4 (visit B m l ((i,u,a)::h))) (t:=W-1)
        (fun a _ => by have := (g u a).1; simp only [hold,W]; omega)
      have s : 0 < W := by
        unfold W work
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      rw [T,Nat.sub_add_cancel s] at t
      exact Nat.le_trans t (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by unfold input; omega)) _)
    have hmem (u : Bool) : (Probe.some B.tiles (fun a =>
        hold 4 (visit B m l ((i,u,a)::h)))).peak ≤ P + 4 + B.tiles.length + 1 :=
      some_space (fun a _ => Nat.add_le_add_right (g u a).2 _)
    rw [visit,List.length_cons]
    constructor
    · have r := every_time (l:=[false,true]) (fun u _ => htime u)
      have s : 0 < W := by
        unfold W work
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have k : work (input B) D (l.length+1) = (2*input B + 20)*W := by
        rw [work,Nat.pow_succ,Nat.mul_comm _ (2*input B+20),Nat.mul_assoc]; rfl
      rw [k,Nat.add_mul,Nat.mul_assoc]
      simp only [T,List.length_cons,List.length_nil] at r
      omega
    · have r := every_space (l:=[false,true]) (fun u _ => hmem u)
      simp only [List.length_cons,List.length_nil] at r
      have a : B.tiles.length ≤ input B := by unfold input; omega
      unfold P memory at r
      rw [memory,Nat.succ_mul]
      omega

def stack (I D : Nat) := memory I D D + (D+2)
def exponent (I D : Nat) := (2*I+20)*D + (leaf I D+10) + (D+2)

theorem limits (m : Nat) :
    let D := size m * size m
    (solve B m).ticks ≤ 2^exponent (input B) D ∧ (solve B m).peak ≤ stack (input B) D := by
  let D := size m * size m
  have b := bound B m D (List.range D) [] (by simp)
  rw [List.length_range] at b
  constructor
  · have g (a : Nat) : a ≤ 2^a := Nat.le_of_lt Nat.lt_two_pow_self
    have x : work (input B) D D ≤ 2^((2*input B+20)*D + (leaf (input B) D+10)) := by
      rw [Nat.pow_add,Nat.pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (g _) _) (g _)
    let w := 2^((2*input B+20)*D + (leaf (input B) D+10))
    have y : 0 < w := Nat.two_pow_pos _
    change (visit B m (List.range D) []).ticks + (D+2) ≤ 2^exponent (input B) D
    rw [exponent,Nat.pow_add]
    have a := Nat.mul_le_mul_right (D+2) y
    have z := Nat.mul_le_mul_left w (Nat.lt_two_pow_self (n:=D+2))
    rw [Nat.mul_succ] at z; simp only [Nat.one_mul] at a
    unfold w at *
    omega
  · exact Nat.add_le_add_right b.2 _

theorem space_bound : Polynomial (fun n => stack n (n*n)) := by
  unfold stack memory leaf
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul
theorem time_bound : Polynomial (fun n => exponent n (n*n)) := by
  unfold exponent leaf
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul

end IK.Machine.DFS
