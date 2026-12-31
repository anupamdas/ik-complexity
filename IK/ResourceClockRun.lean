import IK.ResourceClock
namespace IK.Resource.Clock
open Stack Machine Profiles
variable {k : Nat} (i : Fin (k+1))

theorem double (w : Word) (b : Bool) (a : Nat) :
    Span (i,.run) (mem (b::w) a 0) (7*a+3) (i,.run) (mem w (2*a) 0) := by
  have t : Span (i,.run) (mem (b::w) a 0) 1 (i,.pump) (mem w a 0) :=
    Span.one _ _ (c:=(.data,none)) rfl rfl (by funext r; cases r <;> rfl)
  have p := pump i w a 0
  have r := restore i w 0 (2*a)
  simp only [Nat.zero_add] at p r
  exact ((t.add p).add r).change (by omega)

theorem power (w : Word) (a : Nat) :
    ∃ t, Span (i,.run) (mem w a 0) t (i,.pour) (mem [] (2^w.length*a) 0) ∧
       t+7*a ≤ 7*(2^w.length*a)+3*w.length+1 := by
  induction w generalizing a with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact ⟨1,Span.one _ _ (c:=(.data,none)) rfl rfl (by funext r; cases r <;> rfl),by omega⟩
  | cons b w ih =>
    obtain ⟨t,h,u⟩ := ih (2*a)
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨_,(double i w b a).add h,by omega⟩

theorem pour (a b : Nat) :
    Span (i,.pour) (mem (List.replicate b true) a 0) (2*a+1)
      (prev i,.start) (mem (List.replicate (a+b) true) 0 0) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.zero_add]
    exact Span.one _ _ (c:=(.acc,none)) rfl rfl (by funext r; cases r <;> rfl)
  | succ a ih =>
    have u : Span (i,.pour) (mem (List.replicate b true) (a+1) 0)
        1 (i,.emit) (mem (List.replicate b true) a 0) :=
      Span.one _ _ (c:=(.acc,none)) rfl (by simp [update,Stack.read,mem,List.replicate_succ])
        (by funext r; cases r <;> simp [edit,mem,List.replicate_succ])
    have v : Span (i,.emit) (mem (List.replicate b true) a 0)
        1 (i,.pour) (mem (List.replicate (b+1) true) a 0) :=
      Span.one _ _ (c:=(.data,some true)) rfl rfl
        (by funext r; cases r <;> simp [edit,mem,List.replicate_succ])
    rw [show a+1+b = a+(b+1) by omega]
    exact ((u.add v).add (ih _)).change (by omega)

theorem stage (w : Word) (h : i.val ≠ 0) :
    ∃ t, Span (i,.start) (mem w 0 0) t (prev i,.start)
      (mem (List.replicate (2^w.length) true) 0 0) ∧ t ≤ 12*(2^w.length)+3 := by
  have u : Span (i,.start) (mem w 0 0) 1 (i,.run) (mem w 1 0) :=
    Span.one _ _ (c:=(.acc,some true)) (by simp [halt,h]) rfl (by funext r; cases r <;> rfl)
  obtain ⟨t,g,v⟩ := power i w 1
  simp only [Nat.mul_one] at g v
  have a : w.length < 2^w.length := Nat.lt_two_pow_self
  exact ⟨_,(u.add g).add (pour i (2^w.length) 0),by omega⟩

def price (k n : Nat) := k*(12*tower n k+3)

theorem next_bound (k n : Nat) :
    (12*2^n+3)+price k (2^n) ≤ price (k+1) n := by
  have t : tower (2^n) k = tower n (k+1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [tower,ih]; rfl
  unfold price
  rw [t,Nat.succ_mul k]
  have u : 2^n ≤ tower n (k+1) := level_mono n (by omega : 1 ≤ k+1)
  omega

theorem iterations (j) (e : i.val = j) (w : Word) :
    ∃ t y, Span (i,.start) (mem w 0 0) t ((⟨0,by omega⟩ : Fin (k+1)),.start)
      (mem y 0 0) ∧ y.length = tower w.length j ∧
      (0 < j → y = List.replicate (tower w.length j) true) ∧ t ≤ price j w.length := by
  induction j generalizing i w with
  | zero =>
    have u : i = ⟨0,by omega⟩ := Fin.ext e
    rw [u]
    exact ⟨0,w,⟨fun _ _ _ _ _ h => by rwa [Nat.zero_add],fun _ h => h⟩,rfl,by omega,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨t,g,u⟩ := stage i w (by omega)
    by_cases q : j = 0
    · subst j
      have p : prev i = (⟨0,by omega⟩ : Fin (k+1)) := Fin.ext (by simp [prev,e])
      rw [p] at g
      exact ⟨_,_,g,List.length_replicate,fun _ => rfl,by simpa [price,tower] using u⟩
    obtain ⟨r,y,f,a,b,v⟩ := ih (prev i) (by simp [prev,e]) (List.replicate (2^w.length) true)
    have z : tower (2^w.length) j = tower w.length (j+1) := by
      clear e f a b v ih q
      induction j with
      | zero => rfl
      | succ j ih => rw [tower,ih]; rfl
    simp only [List.length_replicate,z] at a b v
    refine ⟨_,_,g.add f,a,?_,Nat.le_trans (Nat.add_le_add u v) (next_bound ..)⟩
    exact fun _ => b (by omega)
end IK.Resource.Clock
