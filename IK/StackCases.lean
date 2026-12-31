import IK.StackBridge
/-!
Decompose words and dispatch on computed tags. A temporary copy is
consumed by a loop whose body empties the remaining control stack.
Consequently the chosen branch is run exactly once.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine
variable {i j m n d : Nat} {s : Mem} {f g h : Word → Word} {T U : Nat → Nat}

def popInto (m j : Nat) := Op.loop m (move m j (m+1)) (move m j (m+1))

theorem pop_run (e : j < m) (h : s (m+1) = []) :
    Cost (popInto m j) s (4*(s m).length+5) (set (set s m []) j ((s m).tail++s j)) := by
  have x := Nat.ne_of_lt e
  generalize a : s m = w
  cases w with
  | nil =>
    simp only [restore s a,List.tail_nil,List.nil_append,same]
    exact (Cost.empty a).up (by simp)
  | cons b w =>
    have p := move_run (set s m w) (Ne.symm x) (by omega : m ≠ m+1) (by omega)
      (by simp [h])
    rw [here,away x,overwrite] at p
    have q := Cost.more (a:=move m j (m+1)) (b:=move m j (m+1)) a (by simp [branch]; exact p)
      (Cost.empty (by rw [away (Ne.symm x),here]))
    exact q.up (by simp only [List.length_cons]; omega)

theorem Builds.tail : Builds List.tail (fun n => 1+(6*n+3)+(4*n+5)) := by
  intro i j m _ l r
  have x := Nat.ne_of_lt l
  obtain ⟨cf,u⟩ := Builds.identity i m (m+2) x (by omega) (by omega)
  refine ⟨.seq cf (popInto m j),fun s n h p => ?_⟩
  have w := h m (Nat.le_refl _)
  have z := u s n (h.weaken (by omega)) p
  rw [w,List.append_nil,id] at z
  have t := z.seq (pop_run r (by simp [h (m+1) (Nat.le_succ _)]))
  rw [here,away (Nat.ne_of_lt r),overwrite,restore s w] at t
  exact t.up (by dsimp only; omega)

def tag (g : Bool → Word) : Word → Word
 | [] => []
 | b::_ => g b

def dispatch (m : Nat) (c : Bool → Op) :=
  Op.loop m (.seq (clear m) (c false)) (.seq (clear m) (c true))

theorem dispatch_run (e : i < m) (l : j < m) {c : Bool → Op} {a : Bool → Word → Word}
    (p : ∀ b y, Free y (m+1) → (y i).length ≤ n →
      Cost (c b) y (U n) (set y j (a b (y i) ++ y j)))
    (h : Free s (m+1)) (t : (s i).length ≤ n) :
    Cost (dispatch m c) s (2*(s m).length+U n+4)
      (set (set s m []) j (tag (fun b => a b (s i)) (s m) ++ s j)) := by
  have x := Nat.ne_of_lt e
  have y := Nat.ne_of_lt l
  generalize z : s m = w
  cases w with
  | nil =>
    simp only [restore s z,tag,List.nil_append,same]
    exact (Cost.empty z).up (by omega)
  | cons b w =>
    have v := erase (set s m w) m
    rw [here,overwrite] at v
    have k := v.seq (p b _ (h.put (Nat.lt_succ_self m) []) (by rwa [away x]))
    rw [away x,away y] at k
    have sel : branch (.seq (clear m) (c false)) (.seq (clear m) (c true)) b =
        .seq (clear m) (c b) := by cases b <;> rfl
    have q := Cost.more (a:=.seq (clear m) (c false)) (b:=.seq (clear m) (c true)) z
      (by rw [sel]; exact k) (Cost.empty (by rw [away (Ne.symm y),here]))
    exact q.up (by simp only [List.length_cons]; omega)

theorem Builds.dispatch {a : Bool → Word → Word}
    (p : Builds f T) (q : ∀ b, Builds (a b) U) :
    Builds (fun w => tag (fun b => a b w) (f w)) (fun n => 1+T n+(2*T n+U n+4)) := by
  intro i j m e l r
  have x := Nat.ne_of_lt l
  obtain ⟨cf,u⟩ := p i m (m+1) x (by omega) (by omega)
  obtain ⟨c,v⟩ := Classical.skolem.mp (fun b => q b i j (m+1) e (by omega) (by omega))
  refine ⟨.seq cf (Code.dispatch m c),fun s n h t => ?_⟩
  have h₁ := h.weaken (Nat.le_succ m)
  have w := h m (Nat.le_refl _)
  have z := u s n h₁ t
  rw [w,List.append_nil] at z
  have k := z.seq (dispatch_run (c:=c) (a:=a) (n:=n) (U:=U) l r (fun b y => v b y n)
    (h₁.put (Nat.lt_succ_self m) _) (by rwa [away x]))
  simp only [here,overwrite,away (Nat.ne_of_lt r),away x,restore s w] at k
  have := p.output t
  exact k.up (by dsimp only; omega)
end IK.Resource.Stack.Code
