import IK.IndexedZeroChecks

/-! Initial powerset enumeration, deletion passes, and final scan.
The recursion parameter in the pass loop is implemented by advancing
a pointer down the original pool, with a sentinel for the extra pass. -/
namespace IK.IndexedZero
open Profiles Resource

variable {u : Input} {B : Nat} {ps qs : Pool}

theorem seed (u : Input) (xs acc : Label) :
    Path u (.seed xs acc) (.extend (xs.reverse ++ acc) [[]]) (xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact Path.once rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact Path.start rfl (ih _)

theorem rev (u : Input) (ps acc : Pool) (r : Reverse) :
    Path u (.reverse ps acc r) (arrived (ps.reverse ++ acc) r) (ps.length+1) := by
  induction ps generalizing acc with
  | nil => exact Path.once rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact Path.start rfl (ih _)

theorem link (u : Input) (x : Nat) (tail : Label) (allRev ps acc : Pool) :
    Path u (.link x tail allRev ps acc)
      (.reverse allRev (ps.reverse.map (x::·) ++ acc) (.extend tail)) (ps.length+1) := by
  induction ps generalizing acc with
  | nil => exact Path.once rfl
  | cons p ps ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append,List.length_cons]
    exact Path.start rfl (ih _)

theorem double (u : Input) (x : Nat) (tail : Label) (ps : Pool) :
    Path u (.extend (x::tail) ps)
      (.extend tail (ps ++ ps.map (x::·))) (3*ps.length+4) := by
  have a := rev u ps [] (.start x tail)
  simp only [List.append_nil,arrived] at a
  have b := link u x tail ps.reverse ps.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  have c := rev u ps.reverse (ps.map (x::·)) (.extend tail)
  simp only [List.reverse_reverse,List.length_reverse,arrived] at c
  exact (Path.start rfl (a.trans (b.trans c))).mono (by omega)

theorem generate (u : Input) (xs tail : Label) :
    Path u (.extend (xs.reverse ++ tail) [[]])
      (.extend tail (subsets xs)) (xs.length*(3*2^xs.length+4)) := by
  induction xs generalizing tail with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons x xs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,subsets]
    have a := (ih (x::tail)).trans (double u x tail (subsets xs))
    apply a.mono
    rw [subset_length,← Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) _)

def Fits (B : Nat) (qs : Pool) :=
  qs.length ≤ B ∧ ∀ q ∈ qs, q.length ≤ B

theorem Fits.filter (h : Fits B qs) (p : Label → Bool) : Fits B (qs.filter p) :=
  ⟨Nat.le_trans (List.length_filter_le _ _) h.1,fun _ e => h.2 _ (List.mem_filter.mp e).1⟩

theorem filtering (count : Pool) (e : u.ids.length ≤ B) (h : Fits B qs)
    (ps acc : Pool) (w : ∀ p ∈ ps, p.length ≤ B) :
    Path u (.filter count qs ps acc)
      (.reverse ((ps.filter (legalB u qs)).reverse ++ acc) [] (.again count))
      (ps.length*(legalCost B + 2)+1) := by
  induction ps generalizing acc with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact Path.once rfl
  | cons p ps ih =>
    obtain ⟨hp,hr⟩ := List.forall_mem_cons.mp w
    have d := legal_run u hp e h.1 h.2 [] (.store count qs p ps acc)
    let add := if legalB u qs p then p :: acc else acc
    have j : Path u (.filter count qs (p::ps) acc) (.filter count qs ps add)
        (legalCost B + 1 + 1) := (Path.start rfl d).trans (Path.once rfl)
    have g : ((p::ps).filter (legalB u qs)).reverse ++ acc =
        (ps.filter (legalB u qs)).reverse ++ add := by
      unfold add
      rw [List.filter_cons]
      split <;> simp
    rw [g,List.length_cons,Nat.succ_mul]
    exact (j.trans (ih add hr)).mono (by omega)

def roundCost (B : Nat) := B*(legalCost B + 2) + B + 3

theorem round_step (count : Pool) (p : Label) (e : u.ids.length ≤ B) (h : Fits B qs) :
    Path u (.round (p::count) qs)
      (.round count (qs.filter (legalB u qs))) (roundCost B) := by
  have f := filtering count e h qs [] h.2
  rw [List.append_nil] at f
  have r := rev u (qs.filter (legalB u qs)).reverse [] (.again count)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,arrived] at r
  apply (Path.start rfl (f.trans r)).mono
  have := Nat.mul_le_mul_right (legalCost B + 2) h.1
  have := (h.filter (legalB u qs)).1
  unfold roundCost
  omega

def remaining (u : Input) : Nat → Pool → Pool
  | 0, qs => qs
  | k+1, qs => let ps := remaining u k qs; ps.filter (legalB u ps)

theorem remaining_ok (h : Fits B qs) (u : Input) (k) :
    Fits B (remaining u k qs) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.filter _

theorem rounds (count tail : Pool) (e : u.ids.length ≤ B) (h : Fits B qs) :
    Path u (.round (count.reverse ++ tail) qs)
      (.round tail (remaining u count.length qs)) (count.length*roundCost B) := by
  induction count generalizing tail with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons p count ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.succ_mul]
    exact (ih (p::tail)).trans (round_step tail p e (remaining_ok h _ _))

theorem final_run (u : Input) (h : Fits B qs) :
    Path u (.round [] qs) (.halt (allHaveB u.root qs)) (finalCost B + 1 + 1) :=
  (Path.start rfl (all_run u u.root h.1 h.2 [] .finish)).trans (Path.once rfl)

def answer (u : Input) :=
  allHaveB u.root (remaining u (2^u.ids.length+1) (subsets u.ids))

def total (B : Nat) :=
  (B+1) + B*(3*B+4) + 1 + (B+1)*roundCost B + (finalCost B+1+1)

theorem executes (u : Input) (e : u.ids.length ≤ B) (d : 2^u.ids.length ≤ B) :
    Runs u (total B) (answer u) := by
  let ps := subsets u.ids
  have len : ps.length = 2^u.ids.length := subset_length _
  have f : Fits B ps := ⟨len ▸ d,fun _ m => Nat.le_trans (sublen m) e⟩
  have r := rounds ([]::ps).reverse [] e f
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_cons,len] at r
  have a := (seed u u.ids []).trans (generate u u.ids [])
  have b := a.trans (Path.once (z:=.round ([]::ps) ps) rfl)
  have c := final_run u (remaining_ok f u (2^u.ids.length+1))
  apply ((b.trans r).trans c).mono
  unfold total
  have := Nat.mul_le_mul e (Nat.add_le_add_right (Nat.mul_le_mul_left 3 d) 4)
  have := Nat.mul_le_mul_right (roundCost B) (Nat.add_le_add_right d 1)
  omega

theorem poly : Polynomial total := by
  unfold total roundCost finalCost legalCost oneCost offerCost incCost
  repeat' first | exact Polynomial.base | exact Polynomial.const _ |
    apply Polynomial.add | apply Polynomial.mul

end IK.IndexedZero
