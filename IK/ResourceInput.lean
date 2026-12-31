import IK.ResourceSpace
/-! An ordinary binary input alphabet. Three-bit tags are followed by
subterms in prefix order. An atom is followed by its binary index, with
one continuation bit for each digit. Parsing a valid input uses linear
cell operations apart from binary digit shifts. -/
namespace IK.Resource.Input
open F

def digits (n : Nat) : List Bool :=
  if n = 0 then [true] else false :: decide (n%2 = 1) :: digits (n/2)
termination_by n
decreasing_by omega

def digitRead : List Bool → Option (Nat × List Bool)
 | true::s => some (0,s)
 | false::b::s =>
   match digitRead s with
   | none => none
   | some (n,u) => some (2*n+(if b then 1 else 0),u)
 | _ => none

theorem digits_spec (n : Nat) (s : List Bool) :
    digitRead (digits n ++ s) = some (n,s) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · next e => subst n; rfl
    · rw [List.cons_append,List.cons_append,digitRead,ih (n/2) (by omega)]
      simp only [decide_eq_true_eq]
      split <;> simp only [Option.some.injEq,Prod.mk.injEq,and_true] <;> omega

theorem digit_bound {n : Nat} (i) (h : n < 2^i) : (digits n).length ≤ 2*i+1 := by
  induction i generalizing n with
  | zero =>
    have : n = 0 := by simp at h; omega
    subst n; rw [digits]; simp
  | succ i ih =>
    rw [Nat.pow_succ] at h
    have := ih (n:=n/2) (by omega)
    rw [digits]; split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem binary_width (n : Nat) : (digits n).length ≤ 2*(n.log2+1)+1 :=
  digit_bound _ Nat.lt_log2_self

def bits : F Nat → List Bool
 | .atom n => false::false::false::digits n
 | .bot => [false,false,true]
 | .conj a b => false::true::false::(bits a ++ bits b)
 | .disj a b => false::true::true::(bits a ++ bits b)
 | .impl a b => true::false::false::(bits a ++ bits b)
 | .box a => true::false::true::bits a
 | .dia a => true::true::false::bits a

theorem size (a : F Nat) : a.len ≤ (bits a).length := by
  induction a <;> simp only [len,bits,List.length_cons,List.length_append,List.length_nil] <;> omega

theorem sub_bits {a b : F Nat} (h : b ∈ a.subs) : (bits b).length ≤ (bits a).length := by
  induction a with
  | atom | bot => obtain rfl := List.mem_singleton.mp h; exact Nat.le_refl _
  | conj x y l r | disj x y l r | impl x y l r =>
    simp only [subs,List.mem_cons,List.mem_append] at h
    rcases h with (rfl|e)|e
    · exact Nat.le_refl _
    · have := l e; simp only [bits,List.length_append,List.length_cons]; omega
    · have := r e; simp only [bits,List.length_append,List.length_cons]; omega
  | box x l | dia x l =>
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_refl _
    · have := l e; simp only [bits,List.length_cons]; omega

structure Read where
  result : Option (F Nat × List Bool)
  steps : Nat

def unary (f : F Nat → F Nat) (r : Read) : Read :=
  ⟨r.result.map (fun x => (f x.1,x.2)), r.steps+6⟩

def binary (f : F Nat → F Nat → F Nat) (g : List Bool → Read) (s : List Bool) : Read :=
  let r := g s
  match r.result with
  | none => ⟨none,r.steps+6⟩
  | some (a,u) =>
    let t := g u
    ⟨t.result.map (fun x => (f a x.1,x.2)),r.steps+t.steps+6⟩

def scan : Nat → List Bool → Read
 | 0,_ => ⟨none,1⟩
 | _+1,false::false::false::s =>
    let r := digitRead s
    ⟨r.map (fun x => (.atom x.1,x.2)),6+s.length*(s.length+1)⟩
 | _+1,false::false::true::s => ⟨some (.bot,s),6⟩
 | i+1,false::true::false::s => binary conj (scan i) s
 | i+1,false::true::true::s => binary disj (scan i) s
 | i+1,true::false::false::s => binary impl (scan i) s
 | i+1,true::false::true::s => unary box (scan i s)
 | i+1,true::true::false::s => unary dia (scan i s)
 | _+1,_ => ⟨none,1⟩

theorem parse (a : F Nat) (i : Nat) (s : List Bool) (u : a.len ≤ i) :
    (scan i (bits a ++ s)).result = some (a,s) := by
  induction a generalizing s i <;> cases i <;> simp only [len] at u <;> try omega
  case atom => simp [bits,scan,digits_spec]
  case bot => rfl
  case conj a b l r i | disj a b l r i | impl a b l r i =>
    simp only [bits,List.cons_append,List.append_assoc,scan,binary,l i _ (by omega),
      r i _ (by omega)] <;> rfl
  case box a ih i | dia a ih i =>
    simp only [bits,List.cons_append,scan,unary,ih i _ (by omega)] <;> rfl

def price (n : Nat) := 6 + n*(n+1)
theorem parse_bound (a : F Nat) (i n : Nat) (s : List Bool) (u : a.len ≤ i)
    (b : (bits a ++ s).length ≤ n) :
    (scan i (bits a ++ s)).steps ≤ a.len * price n := by
  induction a generalizing s i <;> cases i <;> simp only [len] at u <;> try omega
  case atom x i =>
    simp only [bits,List.cons_append,List.length_cons,scan,len,Nat.one_mul] at b ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
  case bot => simp [bits,scan,len,price]
  case conj a d l r i | disj a d l r i | impl a d l r i =>
    simp only [bits,List.cons_append,List.append_assoc,List.length_cons] at b
    have p := l i (bits d ++ s) (by omega) (by omega)
    have q := r i s (by omega) (by rw [List.length_append] at b; omega)
    simp only [bits,List.cons_append,List.append_assoc,scan,binary,parse a i _ (by omega),len,Nat.add_mul,Nat.one_mul]
    have : 6 ≤ price n := Nat.le_add_right _ _; omega
  case box a ih i | dia a ih i =>
    simp only [bits,List.cons_append,List.length_cons] at b
    have p := ih i s (by omega) (by omega)
    simp only [bits,List.cons_append,scan,unary,len,Nat.add_mul,Nat.one_mul]
    have : 6 ≤ price n := Nat.le_add_right _ _; omega

def read (l : List Bool) : Read := scan l.length l
theorem read_spec (a : F Nat) : (read (bits a)).result = some (a,[]) ∧
    (read (bits a)).steps ≤ (bits a).length*price (bits a).length := by
  have p := parse a _ [] (size a)
  have q := parse_bound a _ (bits a).length [] (size a) (by simp)
  simp only [List.append_nil] at p q
  exact ⟨p,Nat.le_trans q (Nat.mul_le_mul_right _ (size a))⟩

theorem unique {a b : F Nat} : bits a = bits b ↔ a = b := by
  constructor
  · intro h
    have u := (read_spec a).1
    rw [h,(read_spec b).1] at u
    exact (Prod.mk.inj (Option.some.inj u)).1.symm
  · exact congrArg _
end IK.Resource.Input
