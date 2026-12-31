import IK.IndexedZeroMachine

/-! Running the Boolean part of the machine with an arbitrary saved
continuation. Bounds in this file concern real transition sequences.
The auxiliary Boolean functions specify the target value only. -/
namespace IK.IndexedZero

def Has (x : Nat) (p : Label) := decide (x ∈ p)
def SubsetB (p q : Label) := p.all (fun x => Has x q)
def Offers (p : Label) (a b : Nat) (qs : Pool) :=
  qs.any fun q => SubsetB p q && (Has a q && !Has b q)

def judge (p : Label) (x : Nat) (qs : Pool) (r : Row) : Bool :=
  if r.depth = 0 then
    let a := r.left
    let b := r.right
    match r.tag with
    | 1 => !(Has x p)
    | 2 => Has x p == (Has a p && Has b p)
    | 3 => Has x p == (Has a p || Has b p)
    | 4 => (!Has x p || (!Has a p || Has b p)) && (Has x p || Offers p a b qs)
    | _ => true
  else true

def legalB (u : Input) (qs : Pool) (p : Label) :=
  u.ids.all fun x => judge p x qs (fetch u x)

def allHaveB (x : Nat) (ps : Pool) := ps.all (Has x)

def Eval (u : Input) (a : Task) (b : Bool) (t : Nat) :=
  ∀ s k, Path u (.eval a s k) (.ret b s k) t

variable {u : Input} {a r : Task} {b c : Bool} {t m B : Nat} {p q : Label} {ps qs : Pool}

theorem Eval.mono (h : Eval u a b t) (e : t ≤ m) : Eval u a b m :=
  fun s k => (h s k).mono e

theorem Eval.open (h : Eval u a b t)
    (e : ∀ s k, step u (.eval r s k) = .eval a s k) : Eval u r b (t+1) :=
  fun s k => Path.start (e s k) (h s k)

theorem Eval.raw (u : Input) (b : Bool) : Eval u (.raw b) b 1 :=
  fun _ _ => Path.once rfl

theorem Eval.gate (op : Op) (h : Eval u a b t) (e : Eval u r c m) :
    Eval u (.gate op a r) (op.act b c) (t+m+3) := by
  intro s k
  have p := Path.start (s:=.eval (.gate op a r) s k) rfl (h (.left op r::s) k)
  have q := Path.start (s:=.ret b (.left op r::s) k) rfl (e (.right op b::s) k)
  exact ((p.trans q).trans (Path.once (z:=.ret (op.act b c) s k) rfl)).mono (by omega)

theorem has_run (u : Input) (x : Nat) (p : Label) : Eval u (.has x p) (Has x p) (p.length+1) := by
  induction p with
  | nil => exact fun _ _ => Path.once rfl
  | cons y p ih =>
    by_cases h : x = y
    · have a : Has x (y::p) = true := by simp [Has,h]
      rw [a]
      exact fun _ _ => (Path.once (by simp [step,h])).mono (by omega)
    · have a : Has x (y::p) = Has x p := by simp [Has,h]
      rw [a]
      exact ih.open (by intros; simp [step,h])

def incCost (B : Nat) := B*(B+5)+1

theorem sub_run (u : Input) (h : p.length ≤ B) (e : q.length ≤ B) :
    Eval u (.sub p q) (SubsetB p q) (incCost B) := by
  suffices Eval u (.sub p q) (SubsetB p q) (p.length*(B+5)+1) from
    this.mono (Nat.succ_le_succ (Nat.mul_le_mul_right _ h))
  clear h
  induction p with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact fun _ _ => Path.once rfl
  | cons x p ih =>
    have w := Eval.gate .both (has_run u x q) ih
    have r := w.open (r:=.sub (x::p) q) (fun _ _ => rfl)
    rw [List.length_cons,Nat.succ_mul]
    exact r.mono (by omega)

def offerCost (B : Nat) := B*(incCost B + 2*B + 12)+1

theorem offer_run (u : Input) (x y : Nat) (h : p.length ≤ B)
    (w : qs.length ≤ B) (f : ∀ q ∈ qs, q.length ≤ B) :
    Eval u (.offers p x y qs) (Offers p x y qs) (offerCost B) := by
  suffices Eval u (.offers p x y qs) (Offers p x y qs)
      (qs.length*(incCost B + 2*B + 12)+1) from
    this.mono (Nat.succ_le_succ (Nat.mul_le_mul_right _ w))
  clear w
  induction qs with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact fun _ _ => Path.once rfl
  | cons q qs ih =>
    obtain ⟨le,t⟩ := List.forall_mem_cons.mp f
    have hit := Eval.gate .both (sub_run u h le) (Eval.gate .unlessB (has_run u x q) (has_run u y q))
    have r := (Eval.gate .either hit (ih t)).open (r:=.offers p x y (q::qs)) (fun _ _ => rfl)
    rw [List.length_cons,Nat.succ_mul]
    exact r.mono (by omega)

def oneCost (B : Nat) := offerCost B+4*B+20

theorem cell_run (u : Input) (r : Row) (x : Nat) (h : p.length ≤ B)
    (w : qs.length ≤ B) (f : ∀ q ∈ qs, q.length ≤ B) :
    Eval u (cell p x qs r) (judge p x qs r) (oneCost B) := by
  have v := has_run u x p
  have l := has_run u r.left p
  have j := has_run u r.right p
  have o := offer_run u r.left r.right h w f
  simp only [cell,judge]
  unfold oneCost
  split
  · generalize r.tag = n
    rcases n with _|_|_|_|_|n
    · exact (Eval.raw u true).mono (by omega)
    · exact (Eval.gate .unlessB (Eval.raw u true) v).mono (by omega)
    · exact (Eval.gate .same v (Eval.gate .both l j)).mono (by omega)
    · exact (Eval.gate .same v (Eval.gate .either l j)).mono (by omega)
    · exact (Eval.gate .both (Eval.gate .implies v (Eval.gate .implies l j))
        (Eval.gate .either v o)).mono (by omega)
    · exact (Eval.raw u true).mono (by omega)
  · exact (Eval.raw u true).mono (by omega)

def legalCost (B : Nat) := B*(oneCost B+5)+1

theorem legal_run (u : Input) (h : p.length ≤ B) (e : u.ids.length ≤ B)
    (w : qs.length ≤ B) (f : ∀ q ∈ qs, q.length ≤ B) :
    Eval u (.legal p u.ids qs) (legalB u qs p) (legalCost B) := by
  suffices ∀ xs : Label, Eval u (.legal p xs qs) (xs.all fun x => judge p x qs (fetch u x))
      (xs.length*(oneCost B+5)+1) from
    (this u.ids).mono (Nat.succ_le_succ (Nat.mul_le_mul_right _ e))
  intro xs
  induction xs with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact fun _ _ => Path.once rfl
  | cons x xs ih =>
    have j := (cell_run u (fetch u x) x h w f).open (r:=.one p x qs) (fun _ _ => rfl)
    have r := (Eval.gate .both j ih).open (r:=.legal p (x::xs) qs) (fun _ _ => rfl)
    rw [List.length_cons,Nat.succ_mul]
    exact r.mono (by omega)

def finalCost (B : Nat) := B*(B+5)+1

theorem all_run (u : Input) (x : Nat) (w : ps.length ≤ B) (f : ∀ p ∈ ps, p.length ≤ B) :
    Eval u (.allHave x ps) (allHaveB x ps) (finalCost B) := by
  suffices Eval u (.allHave x ps) (allHaveB x ps) (ps.length*(B+5)+1) from
    this.mono (Nat.succ_le_succ (Nat.mul_le_mul_right _ w))
  clear w
  induction ps with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact fun _ _ => Path.once rfl
  | cons p ps ih =>
    obtain ⟨le,t⟩ := List.forall_mem_cons.mp f
    have r := (Eval.gate .both (has_run u x p) (ih t)).open (r:=.allHave x (p::ps)) (fun _ _ => rfl)
    rw [List.length_cons,Nat.succ_mul]
    exact r.mono (by omega)

end IK.IndexedZero
