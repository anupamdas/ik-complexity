import IK.IndexedRequest
import IK.IndexedEncode

/-! Local instructions in the indexed search. A comparison of label
membership scans the entire list in the worst case. The height bound
below also includes the two nested scans in a comparison of children. -/
namespace IK.Indexed
open Profiles Diagram IndexedZero
variable {α : Type} [DecidableEq α] {S : List (F α)} {a f : F α} {b r d : Nat}
  {l s : Forest α} {p q : Code α}

def testCost (n b d : Nat) := (d+2)*(2*b+2*n+8)+d+3

theorem test_floor (n b d : Nat) : 2*b + 2*n + 8 ≤ testCost n b d := by
  have t := Nat.le_mul_of_pos_left (2*b+2*n+8) (show 0 < d+2 by omega)
  unfold testCost
  omega

omit [DecidableEq α] in
theorem Sized.fields (v : Sized S r b p) :
    lab p ⊆ S ∧ (lab p).length ≤ S.length ∧ Fits S (r-1) b (kids p) := by
  obtain ⟨l,h,m⟩ := v
  exact ⟨h.subset m,(h.member m).1,(h.member m).2.1⟩

omit [DecidableEq α] in
theorem Fits.sizes (v : Fits S r b l) : ∀ p ∈ l, Sized S r b p :=
  fun _ m => ⟨l,v,m⟩

def sign (x : Bool) (P : Prop) := if x then P else ¬ P

theorem label_run {L : List (F α)} (u : Input) (x : Bool) (m : f ∈ S) (h : L ⊆ S) :
    Checks (step u) (.test x (idx S f) (L.map (idx S))) (L.length+1) (sign x (f ∈ L)) := by
  induction L with
  | nil => exact Checks.stop (a:=!x) rfl (by cases x <;> simp [sign])
  | cons g L ih =>
    have j := h List.mem_cons_self
    have d := ih (fun _ q => h (List.mem_cons_of_mem _ q))
    by_cases v : idx S g = idx S f
    · have e := (idx_inj j m).mp v
      exact Checks.stop (a:=x) (by simp [step,localStep,v])
        (by cases x <;> simp [sign,e])
    · have e := mt (idx_inj j m).mpr v
      exact Checks.iff (by simp [Ne.symm e]) (Checks.go (by simp [step,localStep,v]) d)

theorem read_id (x : Bool) (m : f ∈ S) (v : Sized S r b p) :
    Checks (step (input S a)) (.test x (idx S f) (enc S p).ids)
      (S.length+1) (sign x (f ∈ lab p)) := by
  rw [enc_ids]
  exact Checks.mono (Nat.succ_le_succ v.fields.2.1) (label_run _ _ m v.fields.1)

theorem test_ok (m : f ∈ S) (v : Sized S r b p) (d : Nat) :
    Checks (step (input S a)) (.test true (idx S f) (enc S p).ids)
      (testCost S.length b d) (f ∈ lab p) :=
  Checks.mono (by have := test_floor S.length b d; omega) (read_id true m v)

def quant (z : Bool) (l : Forest α) (P : Code α → Prop) :=
  if z then ∀ p ∈ l, P p else ∃ p ∈ l, P p

theorem child_run (z x : Bool) (m : f ∈ S) (v : ∀ p ∈ l, Sized S r b p) :
    Checks (step (input S a)) (.children z x (idx S f) (packF S l))
      (S.length+1+l.length) (quant z l (fun p => sign x (f ∈ lab p))) := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.add_zero]
    exact Checks.stop (a:=z) rfl (by cases z <;> simp [quant])
  | cons p l ih =>
    obtain ⟨f1,f2⟩ := List.forall_mem_cons.mp v
    have t := Checks.mono (Nat.le_add_right (S.length+1) l.length) (read_id (a:=a) x m f1)
    rw [List.length_cons,← Nat.add_assoc]
    cases z with
    | false =>
      exact Checks.iff (by simp [quant]) (Checks.either rfl t (ih f2))
    | true =>
      exact Checks.iff (by simp [quant]) (Checks.both rfl t (ih f2))

theorem omit_ok (m : f ∈ S) (v : Fits S r b l) (d : Nat) :
    Checks (step (input S a)) (.children false false (idx S f) (packF S l))
      (testCost S.length b d) (∃ p ∈ l, f ∉ lab p) :=
  Checks.mono (by have := test_floor S.length b d; have := v.length; omega)
    (child_run false false m v.sizes)

theorem local_ok (cl : Stock S) (m : f ∈ S) (v : Sized S r b p) (d : Nat) :
    Checks (step (input S a)) (.loc (idx S f) (enc S p))
      (testCost S.length b d) (Local p f) := by
  have cost := test_floor S.length b d
  have sub := cl f m
  have yes := read_id (a:=a) true m v
  have no := read_id (a:=a) false m v
  have cs := v.fields.2.2
  have n := cs.length
  have imp (P Q : Prop) : (¬ P ∨ Q) ↔ (P → Q) :=
    ⟨fun h t => h.resolve_left (fun f => f t),fun h => (Classical.em P).elim (fun t => .inr (h t)) Or.inl⟩
  cases f with
  | atom x =>
    apply Checks.mono (show 1 ≤ testCost S.length b d by omega)
    exact Checks.stop (a:=true) (by simp [step,localStep,fetch_idx a m,row]) (by simp [Local])
  | bot =>
    exact Checks.mono (by omega)
      (Checks.go (by simp [step,localStep,fetch_idx a m,row]) no)
  | conj x y | disj x y | impl x y =>
    have u : x ∈ S := sub (by simp [F.subs,F.mem_subs])
    have w : y ∈ S := sub (by simp [F.subs,F.mem_subs])
    have tx := read_id (a:=a) true u v
    have ty := read_id (a:=a) true w v
    have nx := read_id (a:=a) false u v
    have fst := Checks.mono (Nat.le_succ _) yes
    have nfst := Checks.mono (Nat.le_succ _) no
    apply Checks.mono (show S.length+1+1+1 ≤ testCost S.length b d by omega)
    first
    | exact Checks.same (by simp [step,localStep,fetch_idx a m,row]) fst
        (Checks.both (x:=.parts .both (enc S p).ids (idx S x) (idx S y)) rfl tx ty)
    | exact Checks.same (by simp [step,localStep,fetch_idx a m,row]) fst
        (Checks.either (x:=.parts .either (enc S p).ids (idx S x) (idx S y)) rfl tx ty)
    | exact Checks.iff (imp _ _) (Checks.either (by simp [step,localStep,fetch_idx a m,row]) nfst
        (Checks.iff (imp _ _)
          (Checks.either (x:=.parts .same (enc S p).ids (idx S x) (idx S y)) rfl nx ty)))
  | box x =>
    have u : x ∈ S := sub (by simp [F.subs,F.mem_subs])
    have ch := child_run (a:=a) true true u cs.sizes
    have nfst := Checks.mono (Nat.le_add_right (S.length+1) (kids p).length) no
    apply Checks.mono (show S.length+1+(kids p).length+1 ≤ testCost S.length b d by omega)
    exact Checks.iff (imp _ _) (Checks.either (by simp [step,localStep,fetch_idx a m,row]) nfst ch)
  | dia x =>
    have u : x ∈ S := sub (by simp [F.subs,F.mem_subs])
    have ch := child_run (a:=a) false true u cs.sizes
    have fst := Checks.mono (Nat.le_add_right (S.length+1) (kids p).length) yes
    apply Checks.mono (show S.length+1+(kids p).length+1 ≤ testCost S.length b d by omega)
    exact Checks.same (by simp [step,localStep,fetch_idx a m,row]) fst ch

theorem end_ok (cl : Stock S) (m : f ∈ S) (v : Sized S r b p) (d : Nat) :
    Checks (step (input S a)) (.endAt (idx S f) (enc S p))
      (testCost S.length b d) (result f p) := by
  have cost := test_floor S.length b d
  have sub := cl f m
  cases f with
  | impl x y =>
    have u : x ∈ S := sub (by simp [F.subs,F.mem_subs])
    have w : y ∈ S := sub (by simp [F.subs,F.mem_subs])
    have tx := read_id (a:=a) true u v
    have ny := read_id (a:=a) false w v
    apply Checks.mono (show S.length+1+1 ≤ testCost S.length b d by omega)
    apply Checks.iff _ (Checks.both (by simp [step,localStep,fetch_idx a m,row]) tx ny)
    simp [sign,result]
  | box x =>
    have u : x ∈ S := sub (by simp [F.subs,F.mem_subs])
    have cs := v.fields.2.2
    have n := cs.length
    have ch := child_run (a:=a) false false u cs.sizes
    apply Checks.mono (show S.length+1+(kids p).length+1 ≤ testCost S.length b d by omega)
    apply Checks.iff _ (Checks.go (by simp [step,localStep,fetch_idx a m,row]) ch)
    simp [quant,sign,result]
  | _ =>
    apply Checks.mono (show 1 ≤ testCost S.length b d by omega)
    exact Checks.stop (a:=false) (by simp [step,localStep,fetch_idx a m,row]) (by simp [result])

end IK.Indexed
