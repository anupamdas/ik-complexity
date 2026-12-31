import IK.Square
/-! Read a winning cell strategy as a strategy choosing one row
after each first-column request. The irrelevant requests can be fixed. -/
namespace IK.Machine
open Tile Tile.Square
variable {γ : Type} {m k n : Nat} {B : Square γ}
abbrev Row (γ : Type) := Nat → Letter γ

structure Whole (B : Square γ) (m k : Nat) (r : Row γ) : Prop where
  tile : ∀ i, i < size m → (r i).2 ∈ B.tiles
  adj : ∀ i, i+1 < size m → (r i,r (i+1)) ∈ B.horizontal
  init : k = 0 → r 0 ∈ B.initial
  final : k = size m - 1 → r (size m - 1) ∈ B.final

def Follows (B : Square γ) (m : Nat) (p r : Row γ) :=
  ∀ i, i < size m → (p i,r i) ∈ B.vertical

def Runs (B : Square γ) (m : Nat) : Nat → Nat → Row γ → Prop
 | _,0,_ => True
 | k,n+1,p => ∀ u, ∃ r : Row γ, (r 0).1 = u ∧ Whole B m k r ∧
   (0 < k → Follows B m p r) ∧ Runs B m (k+1) n r

def Coherent (B : Square γ) (m : Nat) (h : History γ) :=
  ∀ r ∈ h, ∀ s ∈ h, B.legalPair m r s

theorem coherent {l : List Nat} {h : History γ} (t : B.playFrom m l h) : Coherent B m h := by
  induction l generalizing h with
  | nil => exact t
  | cons i l ih =>
    obtain ⟨_,_,u⟩ := t false
    exact fun r a s b => ih u r (List.mem_cons_of_mem _ a) s (List.mem_cons_of_mem _ b)

def Part (B : Square γ) (m k i n : Nat) (h : History γ) (r : Row γ) :=
  ∀ j, i ≤ j → j < i+n → (r j).2 ∈ B.tiles ∧ (pack m j k,r j) ∈ h

theorem takeRow {l : List Nat} {h : History γ} (i k n : Nat) (z : Row γ)
    (u : Nat → Bool) (t : B.playFrom m (List.range' (pack m i k) n ++ l) h) :
    ∃ (g : History γ) (r : Row γ), h ⊆ g ∧ B.playFrom m l g ∧ Part B m k i n g r ∧
       ∀ j, i ≤ j → j < i+n → (r j).1 = u j := by
  induction n generalizing i h with
  | zero =>
    simp only [List.range'_zero,List.nil_append] at t
    exact ⟨h,z,fun _ e => e,t,fun _ a b => by omega,fun _ a b => by omega⟩
  | succ n ih =>
    rw [List.range'_succ,List.cons_append] at t
    obtain ⟨a,v,f⟩ := t (u i)
    obtain ⟨g,r,c,p,q,e⟩ := ih (h:=(pack m i k,u i,a)::h) (i+1) f
    refine ⟨g,(fun j => if j = i then (u i,a) else r j),
      fun _ m => c (List.mem_cons_of_mem _ m),p,?_,?_⟩
    · intro j l b
      by_cases ji : j = i
      · subst j; simp only [if_true]; exact ⟨v,c List.mem_cons_self⟩
      · simp only [if_neg ji]; exact q j (by omega) (by omega)
    · intro j l b
      by_cases ji : j = i
      · subst j; simp only [if_true]
      · simp only [if_neg ji]; exact e j (by omega) (by omega)

theorem blocks (m k n : Nat) :
    List.range' (size m*k) (size m*(n+1)) =
      List.range' (pack m 0 k) (size m) ++ List.range' (size m*(k+1)) (size m*n) := by
  rw [pack,Nat.add_zero,Nat.mul_succ (size m) n,Nat.add_comm (size m*n),
    Nat.mul_succ,Nat.add_zero,List.range'_append_1]

theorem runs_of_play {h : History γ} (p : Row γ) (d : k+n = size m)
    (old : 0 < k → ∀ i, i < size m → (pack m i (k-1),p i) ∈ h)
    (t : B.playFrom m (List.range' (size m*k) (size m*n)) h) :
    Runs B m k n p := by
  induction n generalizing k p h with
  | zero => trivial
  | succ n ih =>
    intro u
    rw [blocks] at t
    obtain ⟨g,r,c,b,a,e⟩ := takeRow 0 k (size m) p (fun j => if j = 0 then u else false) t
    have z := pos m
    have v (i) (i' : i < size m) := a i (by omega) (by omega)
    have ok := coherent b
    have pair (i j) (i' : i < size m) (j' : j < size m) :=
      ok _ (v i i').2 _ (v j j').2
    refine ⟨r,e 0 (by omega) (by omega),⟨fun i a => (v i a).1,?_,?_,?_⟩,?_,?_⟩
    · intro i l
      have q : i < size m := by omega
      exact (pair i (i+1) q l).1 (by simp [lo_pack q,lo_pack l])
        (by simp [hi_pack q,hi_pack l])
    · intro s
      exact (pair 0 0 z z).2.2.1 (lo_pack z k) ((hi_pack z k).trans s)
    · intro s
      have l : size m-1 < size m := by omega
      exact (pair _ _ l l).2.2.2 (lo_pack l k) ((hi_pack l k).trans s)
    · intro s i l
      exact (ok _ (c (old s i l)) _ (v _ l).2).2.1
        (by simp [lo_pack l]) (by simp only [hi_pack l]; omega)
    · exact ih r (by omega) (fun _ i l => (v i l).2) b

theorem runs {m : Nat} (p : Row γ) (t : B.wins m) : Runs B m 0 (size m) p := by
  unfold wins at t
  rw [List.range_eq_range'] at t
  exact runs_of_play (h:=[]) p (Nat.zero_add _) (by omega) t
end IK.Machine
