import IK.StackLists
/-!
The compositional contract leaves the input in place, prepends to
an independent output stack, and restores every auxiliary register.
Registers numbered at least m must initially be empty. The running
time is uniform in the contents of all other stacks.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def Free (s : Mem) (m : Nat) := ∀ j, m ≤ j → s j = []
variable {s : Mem} {m i j l : Nat} {f g : Word → Word} {T U : Nat → Nat}

theorem Free.weaken (h : Free s m) (e : m ≤ l) : Free s l :=
  fun _ a => h _ (Nat.le_trans e a)
theorem Free.put (h : Free s m) (e : i < m) (w) : Free (set s i w) m := by
  intro r b; rw [away (by omega : r ≠ i)]; exact h r b

theorem restore (s : Mem) (h : s i = []) : set s i [] = s := by
  rw [← h,same]

theorem restore2 (s : Mem) (h : s i = []) (e : j ≠ i) (w) :
    set (set s j w) i [] = set s j w := restore _ (by rw [away (Ne.symm e),h])

def Builds (f : Word → Word) (T : Nat → Nat) :=
  ∀ i j m : Nat, i ≠ j → i < m → j < m → ∃ c : Op,
    ∀ s n, Free s m → (s i).length ≤ n →
      Cost c s (T n) (set s j (f (s i) ++ s j))

def Realizes (d : Nat) (f : Word → Word) := ∃ T, Bound d T ∧ Builds f T
abbrev Poly (f : Word → Word) := Realizes 0 f

namespace Builds
theorem output (a : Builds f T) {w : Word} {n} (e : w.length ≤ n) : (f w).length ≤ T n := by
  obtain ⟨_,u⟩ := a 0 1 2 (by decide) (by decide) (by decide)
  have h : Free (init w) 2 := by intro i v; simp [init,show i ≠ 0 by omega]
  have g := (u _ n h (by simpa [init] using e)).grow 1
  simpa [init] using g

theorem up (a : Builds f T) (h : ∀ n, T n ≤ U n) : Builds f U := by
  intro i j m e l r
  obtain ⟨c,t⟩ := a _ _ _ e l r
  exact ⟨c,fun s n v b => (t s n v b).up (h n)⟩

theorem const (w : Word) : Builds (fun _ => w) (fun _ => 2*w.length+1) :=
  fun _ j _ _ _ _ => ⟨pushAll j w,fun s _ _ _ => write s j w⟩

theorem identity : Builds id (fun n => 6*n+3) := by
  intro i j m e l r
  have x := Nat.ne_of_lt l
  have y := Nat.ne_of_lt r
  refine ⟨.seq (transfer i m) (twice m i j),fun s n h b => ?_⟩
  have a := h m (Nat.le_refl _)
  have t := (transfer_run s x).seq (twice_run _ (Ne.symm x) (Ne.symm y) e)
  simp only [here,a,List.append_nil,List.length_reverse,List.reverse_reverse,away x,away y,
    away (Ne.symm e),overwrite,restore2 s a x,same,id] at t ⊢
  exact t.up (by omega)

theorem reverse : Builds List.reverse (fun n => 6*n+3) := by
  intro i j m e l r
  have x := Nat.ne_of_lt l
  have y := Nat.ne_of_lt r
  refine ⟨.seq (twice i j m) (transfer m i),fun s n h b => ?_⟩
  have a := h m (Nat.le_refl _)
  have t := (twice_run s e x y).seq (transfer_run _ (Ne.symm x))
  have z : set (set (set s i []) j ((s i).reverse++s j)) m [] =
      set (set s i []) j ((s i).reverse++s j) :=
    restore _ (by simp [Ne.symm y,Ne.symm x,a])
  simp only [here,a,List.append_nil,List.length_reverse,List.reverse_reverse,away x,away e,
    overwrite,z,commute (Ne.symm e),same] at t
  exact t.up (by dsimp only; omega)

theorem append (a : Builds f T) (b : Builds g U) :
    Builds (fun w => f w ++ g w) (fun n => 1+U n+T n) := by
  intro i j m e l r
  obtain ⟨x,u⟩ := a _ _ _ e l r
  obtain ⟨y,v⟩ := b _ _ _ e l r
  refine ⟨.seq y x,fun s n h t => ?_⟩
  have z := (v s n h t).seq (u _ n (h.put r _) (by rwa [away e]))
  simpa only [here,away e,overwrite,List.append_assoc] using z

theorem compose (a : Builds f T) (b : Builds g U) :
    Builds (fun w => g (f w)) (fun n => 2+T n+U (T n)+(2*T n+1)) := by
  intro i j m _ l r
  have x := Nat.ne_of_lt l
  have y := Nat.ne_of_lt r
  obtain ⟨p,h⟩ := a i m (m+1) x (by omega) (by omega)
  obtain ⟨q,z⟩ := b m j (m+1) (Ne.symm y) (by omega) (by omega)
  refine ⟨.seq (.seq p q) (clear m),fun s n v t => ?_⟩
  have u := v.weaken (Nat.le_succ m)
  have e := v m (Nat.le_refl _)
  have g := h s n u t
  rw [e,List.append_nil] at g
  have k := a.output t
  have w := (g.seq (z _ (T n) (u.put (Nat.lt_succ_self m) _) (by rwa [here]))).seq (erase _ m)
  simp only [away (Ne.symm y),away y,here,commute y,overwrite,restore s e] at w
  exact w.up (by dsimp only; omega)
end Builds
end IK.Resource.Stack.Code
