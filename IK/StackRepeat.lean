import IK.StackIteration
/-!
Generate an input-dependent number of copies of an input-dependent
word. The counter and reusable input are distinct from the output.
Repeated concatenation gives multiplication of unary magnitudes.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def copies (w : Word) : Nat → Word
 | 0 => []
 | t+1 => copies w t ++ w

@[simp] theorem copies_length (w : Word) (t) : (copies w t).length = t*w.length := by
  induction t with
  | zero => simp [copies]
  | succ t ih => rw [copies,List.length_append,ih,Nat.succ_mul]

variable {f g : Word → Word} {T U : Nat → Nat} {s : Mem}
  {i j m n d : Nat} {c : Op}

theorem repeat_loop (ne : i ≠ j) (e : i < m) (l : j < m)
    (h : ∀ s n, Free s (m+1) → (s i).length ≤ n →
      Cost c s (T n) (set s j (f (s i) ++ s j)))
    (u : Free s (m+1)) (v : (s i).length ≤ n) :
    Cost (.loop m c c) s ((s m).length * (T n+1)+1)
      (set (set s m []) j (copies (f (s i)) (s m).length ++ s j)) := by
  have x := Nat.ne_of_lt e
  have y := Nat.ne_of_lt l
  generalize a : s m = w
  induction w generalizing s with
  | nil =>
    simp only [List.length_nil,copies,List.nil_append,restore s a,same]
    exact (Cost.empty a).up (by simp)
  | cons b w ih =>
    have t := h (set s m w) n (u.put (Nat.lt_succ_self m) w) (by rwa [away x])
    rw [away x,away y] at t
    let p := set (set s m w) j (f (s i) ++ s j)
    have a₁ : Free p (m+1) :=
      (u.put (Nat.lt_succ_self m) _).put (by omega : j < m+1) _
    have a₂ : p m = w := by simp [p,Ne.symm y]
    have a₃ : p i = s i := by
      simp [p,ne,x]
    have k := ih a₁ (by rwa [a₃]) a₂
    have z := Cost.more (a:=c) (b:=c) a (by simp [branch]; exact t) k
    rw [a₃] at z
    simp only [p,here,commute y,overwrite] at z
    rw [List.length_cons,Nat.succ_mul,copies,List.append_assoc]
    exact z.up (by omega)

theorem Builds.repeat (a : Builds f T) (b : Builds g U) :
    Builds (fun w => copies (f w) (g w).length) (fun n => 1+U n+(U n*(T n+1)+1)) := by
  intro i j m e l r
  have x := Nat.ne_of_lt l
  have y := Nat.ne_of_lt r
  obtain ⟨cf,u⟩ := a i j (m+1) e (by omega) (by omega)
  obtain ⟨cg,v⟩ := b i m (m+1) x (by omega) (by omega)
  refine ⟨.seq cg (.loop m cf cf),fun s n h p => ?_⟩
  have h₁ := h.weaken (Nat.le_succ m)
  have w := h m (Nat.le_refl _)
  have z := v s n h₁ p
  rw [w,List.append_nil] at z
  have t := z.seq (repeat_loop e l r u (h₁.put (Nat.lt_succ_self m) _) (by rwa [away x]))
  rw [here,away x,away y,overwrite,restore s w] at t
  exact t.up (Nat.add_le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ (b.output p))) _)

theorem Realizes.repeat (a : Realizes d f) (b : Realizes d g) :
    Realizes d (fun w => copies (f w) (g w).length) := by
  obtain ⟨T,e,x⟩ := a; obtain ⟨U,h,y⟩ := b
  have c := Bound.const d 1
  exact ⟨_,(c.add h).add ((h.mul (e.add c)).add c),x.repeat y⟩
end IK.Resource.Stack.Code
