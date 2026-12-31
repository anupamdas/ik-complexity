import IK.StackWords
/-!
A left fold is charged using a bound on every intermediate accumulator.
The stream is evaluated once. Its head chooses between two in-place
programs and is discarded before that program is entered.
-/
namespace IK.Resource.Stack.Code
open Profiles Machine

def PrefixBound (op : Word → Bool → Word) (x w : Word) (B : Nat) :=
  ∀ l r, w = l++r → (l.foldl op x).length ≤ B

variable {i j m n B t : Nat} {s : Mem} {op : Word → Bool → Word}
  {f g : Word → Word} {T U : Nat → Nat}

theorem PrefixBound.before {x w : Word} (h : PrefixBound op x w B) : x.length ≤ B :=
  h [] w rfl
theorem PrefixBound.after {x w : Word} (h : PrefixBound op x w B) :
    (w.foldl op x).length ≤ B := h w [] (List.append_nil _).symm
theorem PrefixBound.tail {x w : Word} {b : Bool} (h : PrefixBound op x (b::w) B) :
    PrefixBound op (op x b) w B := by
  intro l r e; subst w; exact h (b::l) r rfl

theorem fold_loop (steps : Bool → Op)
    (e : i ≠ j) (u : i < m) (v : j < m)
    (cost : ∀ b y, Free y m → (y i).length ≤ B → Cost (steps b) y t (set y i (op (y i) b)))
    (h : Free s m) (p : PrefixBound op (s i) (s j) B) :
    Cost (.loop j (steps false) (steps true)) s ((s j).length*(t+1)+1)
      (set (set s j []) i ((s j).foldl op (s i))) := by
  generalize a : s j = w at p ⊢
  induction w generalizing s with
  | nil =>
    simp only [List.foldl_nil,restore s a,same]
    exact (Cost.empty a).up (by simp)
  | cons b w ih =>
    let x := set s j w
    have l : Free x m := h.put v _
    have r : x i = s i := away e
    have z := cost b x l (by rw [r]; exact p.before)
    rw [r] at z
    let y := set x i (op (s i) b)
    have g : Free y m := l.put u _
    have d : y i = op (s i) b := here ..
    have f : y j = w := by simp [y,x,Ne.symm e]
    have q := ih g f (by rw [d]; exact p.tail)
    have c : branch (steps false) (steps true) b = steps b := by cases b <;> rfl
    have k := Cost.more (a:=steps false) (b:=steps true) a (by rw [c]; exact z) q
    simp only [y,x,here,commute e,overwrite,List.foldl_cons] at k ⊢
    exact k.up (by rw [List.length_cons,Nat.succ_mul]; omega)

def foldTime (F G B V : Nat → Nat) (n) :=
  3 + F n + G n + (G n*(V (B n)+1)+1) + (4*B n+3)

def Bounded (f g : Word → Word) (op : Word → Bool → Word) (B : Nat → Nat) :=
  ∀ w n, w.length ≤ n → PrefixBound op (f w) (g w) (B n)

theorem Builds.fold {A V : Nat → Nat} (a : Builds f T) (b : Builds g U)
    (c : ∀ bit, InPlace (fun w => op w bit) V) (q : Bounded f g op A) :
    Builds (fun w => (g w).foldl op (f w)) (foldTime T U A V) := by
  intro i j m _ l r
  have x := Nat.ne_of_lt l
  have y := Nat.ne_of_lt r
  have z : i ≠ m+1 := by omega
  have d : j ≠ m+1 := by omega
  have e : m ≠ m+1 := by omega
  obtain ⟨cf,u⟩ := a i m (m+2) x (by omega) (by omega)
  obtain ⟨cg,v⟩ := b i (m+1) (m+2) z (by omega) (by omega)
  obtain ⟨steps,lift⟩ := Classical.skolem.mp
    (fun bit => c bit m (m+2) (by omega))
  refine ⟨.seq (.seq (.seq cf cg) (.loop (m+1) (steps false) (steps true))) (move m j (m+1)),
    fun s n h p => ?_⟩
  have hm := h m (Nat.le_refl _)
  have hn := h (m+1) (Nat.le_succ _)
  have h₂ : Free s (m+2) := h.weaken (by omega)
  have t := u s n h₂ p
  rw [hm,List.append_nil] at t
  have h₃ := h₂.put (i:=m) (by omega) (f (s i))
  have k := v _ n h₃ (by rwa [away x])
  rw [away x,away (Ne.symm e),hn,List.append_nil] at k
  have h₄ := h₃.put (i:=m+1) (by omega) (g (s i))
  have bnd := q (s i) n p
  have t₃ := fold_loop (op:=op) (B:=A n) (t:=V (A n)) steps e (by omega) (by omega)
    (fun b s => lift b s (A n)) h₄ (by rw [here,away e,here]; exact bnd)
  rw [here,away e,here,overwrite,restore2 s hn e,overwrite] at t₃
  have all := (((t.seq k).seq t₃).seq
    (move_run _ (Ne.symm y) e d (by simp [Ne.symm e,hn])))
  rw [here,away y,overwrite,restore s hm] at all
  have g' := Nat.mul_le_mul_right (V (A n)+1) (b.output p)
  have f' := bnd.after
  exact all.up (by unfold foldTime; omega)
end IK.Resource.Stack.Code
