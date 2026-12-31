import IK.MachineRows
import IK.ResourceCost
/-! Instrumented DFS for the alternating square game. A cell index,
letter or table pointer fits a word. Terminal verification explicitly
scans all pairs and looks up entries by linear scans of the input tables. -/
namespace IK.Machine.DFS
open Tile Tile.Square Resource Probe
variable {γ β : Type}

def find [DecidableEq β] (l : List β) (z : β) :=
  Probe.some l (fun x => atom (decide (x = z)))

theorem found [DecidableEq β] (l : List β) (z : β) :
    (find l z).ans = true ↔ z ∈ l := by simp [find]

theorem lookup [DecidableEq β] (l : List β) (z : β) :
    (find l z).load ≤ l.length*2+1 :=
  some_load (t:=1) (fun _ _ => Nat.le_refl _)

def check (b : Prop) [Decidable b] (t : Probe) := alt (atom (decide (¬b))) t

theorem passes {b : Prop} [Decidable b] (t : Probe) :
    (check b t).ans = true ↔ (b → t.ans = true) := by
  by_cases a : b <;> simp [check,a]

variable (B : Square γ) [DecidableEq γ]
def pair (m : Nat) (r s : Entry γ) : Probe :=
  hold 20 <| both
    (check (lo m s.1 = lo m r.1 + 1 ∧ hi m r.1 = hi m s.1)
      (find B.horizontal (r.2,s.2)))
    (both (check (lo m r.1 = lo m s.1 ∧ hi m s.1 = hi m r.1 + 1)
      (find B.vertical (r.2,s.2)))
     (both (check (lo m r.1 = 0 ∧ hi m r.1 = 0) (find B.initial r.2))
      (check (lo m r.1 = size m - 1 ∧ hi m r.1 = size m - 1) (find B.final r.2))))

def checkAll (m : Nat) (h : History γ) :=
  every h fun r => every h fun s => pair B m r s

def visit (m : Nat) : List Nat → History γ → Probe
  | [],h => checkAll B m h
  | i::l,h => every [false,true] fun u =>
    Probe.some B.tiles fun a => hold 4 (visit m l ((i,u,a)::h))

def solve (m : Nat) :=
  hold (size m*size m + 2) (visit B m (List.range (size m*size m)) [])

theorem pair_correct (m : Nat) (r s : Entry γ) :
    (pair B m r s).ans = true ↔ B.legalPair m r s := by
  simp only [pair,ans_hold,ans_both,Bool.and_eq_true,passes,found,legalPair,and_imp]

theorem valid (m : Nat) (l : List Nat) (h : History γ) :
    (visit B m l h).ans = true ↔ B.playFrom m l h := by
  induction l generalizing h with
  | nil => simp only [visit,checkAll,ans_every,pair_correct,playFrom]
  | cons i l ih =>
    rw [visit,ans_every,playFrom]
    simp only [ans_some,ans_hold,ih]
    exact ⟨fun f u => f u (by cases u <;> simp),fun f u _ => f u⟩

theorem correct (m : Nat) : (solve B m).ans = true ↔ B.wins m := valid B m _ _

def input := B.tiles.length + B.horizontal.length + B.vertical.length +
  B.initial.length + B.final.length

theorem loadBoth {a b : Probe} {i j : Nat} (h : a.load ≤ i) (g : b.load ≤ j) :
    (both a b).load ≤ i+j+1 := by
  simp only [load,both] at *; omega
theorem loadCheck {b : Prop} [Decidable b] {a : Probe} {i : Nat} (h : a.load ≤ i) :
    (check b a).load ≤ i+2 := by
  simp only [check,alt,atom,load] at *; omega
theorem loadHold {a : Probe} {i : Nat} (n) (h : a.load ≤ i) :
    (hold n a).load ≤ i+n := by
  simp only [load,hold] at *; omega

theorem pair_work (m : Nat) (r s : Entry γ) :
    (pair B m r s).load ≤ 2*input B+40 := by
  have a := lookup B.horizontal (r.2,s.2)
  have b := lookup B.vertical (r.2,s.2)
  have c := lookup B.initial r.2
  have d := lookup B.final r.2
  unfold pair
  refine Nat.le_trans (loadHold 20 (loadBoth (loadCheck a)
    (loadBoth (loadCheck b) (loadBoth (loadCheck c) (loadCheck d))))) ?_
  unfold input; omega

def leaf (n D : Nat) := D * (D*(2*n+40+1)+1+1)+1

theorem leaf_work (m : Nat) (D : Nat) (h : History γ) (q : h.length ≤ D) :
    (checkAll B m h).load ≤ leaf (input B) D := by
  have g (r) : (every h (fun s => pair B m r s)).load ≤ D*(2*input B+40+1)+1 :=
    Nat.le_trans (every_load (fun _ _ => pair_work B m r _)) (timed q _)
  exact Nat.le_trans (every_load (fun _ _ => g _)) (timed q _)
end IK.Machine.DFS
