import IK.ResourceInput
/-! Malformed inputs are rejected. The parser bound is on all strings,
so the upper estimate does not need a promise about the input. -/
namespace IK.Resource.Input
open F

theorem digits_twice (n : Nat) (b : Bool) :
    (digits (2*n + (if b then 1 else 0))).length ≤ (digits n).length+2 := by
  let k := 2*n + (if b then 1 else 0)
  change (digits k).length ≤ _
  rw [digits.eq_1 k]
  split
  · simp
  · have e : k/2 = n := by unfold k; split <;> omega
    rw [e]; simp

theorem digits_consumed (s : List Bool) {n : Nat} {t : List Bool}
    (e : digitRead s = some (n,t)) : (digits n).length + t.length ≤ s.length := by
  induction s using digitRead.induct generalizing n t with
  | case1 s =>
    simp [digitRead] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [digits]; simp [Nat.add_comm]
  | case2 b s h _ => simp [digitRead,h] at e
  | case3 b s m u h ih =>
    rw [digitRead,h] at e
    simp only [Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have := ih h
    have := digits_twice m b
    simp only [List.length_cons]; omega
  | case4 s h j =>
    rcases s with _|⟨_|_,_|⟨b,t⟩⟩ <;> first | contradiction | exact (h _ rfl).elim |
      exact (j _ _ rfl).elim

def fits (s : List Bool) (r : Read) :=
  ∀ a t, r.result = some (a,t) → (bits a).length + t.length ≤ s.length

theorem consumed (i : Nat) (s : List Bool) : fits s (scan i s) := by
  induction i generalizing s with
  | zero => simp [fits,scan]
  | succ i ih =>
    intro a t e
    rcases s with _|⟨_|_,_|⟨_|_,_|⟨_|_,s⟩⟩⟩ <;> try contradiction
    all_goals rw [scan] at e
    · simp at e
      obtain ⟨m,h,rfl⟩ := e
      have := digits_consumed _ h
      simp only [bits,List.length_cons]; omega
    · simp at e; obtain ⟨rfl,rfl⟩ := e; simp only [bits,List.length_cons,List.length_nil]; omega
    all_goals first
    | (simp [unary] at e; obtain ⟨m,h,rfl⟩ := e
       have := ih _ _ _ h
       simp only [bits,List.length_cons]; omega)
    | (unfold binary at e
       cases h : (scan i s).result with
       | none => simp [h] at e
       | some z =>
         rcases z with ⟨b,u⟩
         simp [h] at e
         obtain ⟨m,g,rfl⟩ := e
         have v := ih _ _ _ h
         have w := ih _ _ _ g
         simp only [bits,List.length_cons,List.length_append]; omega)

def left : Option (F Nat × List Bool) → Nat
 | none => 0
 | some (_,s) => s.length

theorem on_binary {i n : Nat} {s : List Bool} (f : F Nat → F Nat → F Nat)
    (ih : ∀ t : List Bool, t.length ≤ n →
      (scan i t).steps + left (scan i t).result * price n ≤ (t.length+1)*price n)
    (u : s.length ≤ n) :
    (binary f (scan i) s).steps + left (binary f (scan i) s).result * price n ≤
      (s.length+4)*price n := by
  have p := ih _ u
  have z : 6 ≤ price n := Nat.le_add_right _ _
  simp only [binary]
  cases h : (scan i s).result with
  | none =>
    rw [h] at p
    simp only [left,Nat.add_mul,Nat.zero_mul] at p ⊢
    omega
  | some q =>
    rcases q with ⟨a,t⟩
    have e := consumed i s a t h
    have r := ih t (by omega)
    rw [h] at p
    simp only [left,Nat.add_mul,Nat.one_mul] at p r ⊢
    rcases w : (scan i t).result with _|⟨b,v⟩ <;>
      rw [w] at r <;> simp only [Option.map,left,Nat.zero_mul] at r ⊢ <;> omega

theorem parse_any (i n : Nat) (s : List Bool) (u : s.length ≤ n) :
    (scan i s).steps + left (scan i s).result * price n ≤ (s.length+1)*price n := by
  have z : 6 ≤ price n := Nat.le_add_right _ _
  induction i generalizing s with
  | zero => simp only [scan,left,Nat.succ_mul,Nat.zero_mul]; omega
  | succ i ih =>
    rcases s with _|⟨_|_,_|⟨_|_,_|⟨_|_,s⟩⟩⟩ <;>
      first | (change 1 + 0 * price n ≤ _; rw [Nat.zero_mul,Nat.succ_mul]; omega) | skip
    all_goals simp only [List.length_cons] at u ⊢
    · have a := Nat.mul_le_mul (show s.length ≤ n by omega) (show s.length+1 ≤ n+1 by omega)
      have v : left (scan (i+1) (false::false::false::s)).result ≤ s.length + 3 := by
        cases h : (scan (i+1) (false::false::false::s)).result with
        | none => exact Nat.zero_le _
        | some q =>
          rcases q with ⟨b,r⟩
          have := consumed _ _ _ _ h
          simp only [List.length_cons,left] at this ⊢
          omega
      rw [Nat.succ_mul]
      apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right (price n) v) (Nat.le_refl _))
      rw [scan,Nat.add_comm]
      exact Nat.add_le_add_left (Nat.add_le_add_left a 6) _
    · rw [scan]
      simp only [left,Nat.succ_mul]; omega
    all_goals first
    | exact on_binary _ ih (by omega)
    | (have p := ih s (by omega)
       rw [scan]
       simp only [unary,Nat.succ_mul] at p ⊢
       rcases h : (scan i s).result with _|⟨a,t⟩ <;> rw [h] at p <;>
         simp only [Option.map,left,Nat.zero_mul] at p ⊢ <;> omega)

def canonical (s : List Bool) : Option (F Nat) :=
  match (read s).result with
  | some (a,[]) => if bits a = s then some a else none
  | _ => none

theorem canonical_iff (s : List Bool) (a : F Nat) : canonical s = some a ↔ bits a = s := by
  constructor
  · intro h
    unfold canonical at h; split at h
    · split at h
      · next b => obtain rfl := Option.some.inj h; exact b
      · contradiction
    · contradiction
  · rintro rfl; simp [canonical,(read_spec a).1]
end IK.Resource.Input
