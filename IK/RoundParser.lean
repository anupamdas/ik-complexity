import IK.RoundLanguages
namespace IK.Classification
open Resource Resource.Schema Resource.Stack IPC Established Round
def parseQ : Word → Option (Nat × WordQ)
 | [] => none
 | false :: s => (Input.canonical s).map (Prod.mk 0)
 | true :: s => (parseQ s).map fun x => (x.1+1,x.2)

theorem parseQ_iff (s : Word) (r : Nat) (a : WordQ) : parseQ s = some (r,a) ↔ pair r a = s := by
  induction s generalizing r with
  | nil => cases r <;> simp [parseQ,pair,List.replicate_succ]
  | cons b s ih =>
    cases b <;> cases r <;> simp [parseQ,pair,List.replicate_succ,Option.map_eq_some,
      Input.canonical_iff,ih,pair]
    all_goals first | exact ih _ | assumption

def unroll (b : Bool) (R : Nat → Bool) (s : Word) :=
  match parseQ s with
  | none => []
  | some (r,a) =>
    if R r ∧ (b = true → a.md ≤ 2) then Writer.print (Round.test b a.subs a r) else []

theorem empty (v : Bool) : ¬ Input.Language v [] := by
  rintro ⟨a,e,_⟩; cases a <;> contradiction

theorem plain_iff (b v : Bool) (a : F Nat) (r : Nat) :
    Input.Language v (Writer.print (Round.test b a.subs a r)) ↔ Query b v a r := by
  rw [Writer.all_printed,Query,stage,atomized]
  rfl

theorem language (b v : Bool) (R : Nat → Bool) (s : Word) :
    Input.Language v (unroll b R s) ↔ lang b v (fun r => R r) s := by
  constructor
  · intro t
    rw [unroll] at t
    split at t
    · exact (empty _ t).elim
    · rename_i r a h
      split at t
      · rename_i g
        exact ⟨r,a,(parseQ_iff ..).mp h,g.1,g.2,(plain_iff ..).mp t⟩
      · exact (empty _ t).elim
  · rintro ⟨r,a,h,p,g,t⟩
    rw [unroll,(parseQ_iff ..).mpr h]
    dsimp only
    rw [if_pos ⟨p,g⟩]
    exact (plain_iff ..).mpr t

def only (d : Nat) (r : Nat) := decide (r = d)

theorem fragment (b v : Bool) (d : Nat) (s : Word) :
    Input.Fragment v d (unroll b (only d) s) ↔ lang b v (fun r => r = d) s := by
  constructor
  · rintro ⟨a,h,_,t⟩
    simpa [only] using (language b v (only d) s).mp ⟨a,h,t⟩
  · rintro ⟨r,a,h,rfl,g,t⟩
    rw [unroll,(parseQ_iff ..).mpr h]
    dsimp only
    rw [if_pos ⟨by simp [only],g⟩]
    apply (Writer.printed .k v _ _ (test_depth b a.subs a r)).mpr
    rwa [Query,stage,atomized] at t

def expanded (n : Nat) := 4 + (5+21*((n+1)*n))*n+n
theorem expansion (r) (a : F Nat) (b : Bool) :
    (test b a.subs a r).len ≤ expanded (pair r a).length := by
  let n := (pair r a).length
  have g : a.len ≤ n ∧ r ≤ n := by
    have := Input.size a; simp only [n,pair,List.length_append,List.length_replicate,List.length_cons]; omega
  have t := Nat.le_trans (len_subs a) (Nat.mul_le_mul (Nat.succ_le_succ g.1) g.1)
  exact Nat.le_trans (len_test b _ _ _) (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul_left 21 t) _) g.2) _) g.1)

theorem unroll_size (b : Bool) (R : Nat → Bool) :
    ∃ B, Polynomial B ∧ ∀ s, (unroll b R s).length ≤ B s.length := by
  have p : Polynomial expanded := by
    unfold expanded
    repeat' first | exact Polynomial.base | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul
  refine ⟨_,Writer.budget_poly p (Polynomial.const 1),fun s => ?_⟩
  rw [unroll]
  split
  · exact Nat.zero_le _
  · rename_i r a h
    split
    · have e := Writer.fee_bound (expansion r a b) (Nat.le_refl 1)
      rw [← (parseQ_iff ..).mp h]
      exact Nat.le_trans e.1 e.2
    · exact Nat.zero_le _

def deliver (b : Bool) (a : WordQ) (r) := pair r (choose b a)
theorem delivery (a : WordQ) {r} (h : a.md ≤ r) (b v) (R : Nat → Prop) (s : R r) :
    lang b v R (deliver b a r) ↔ (Valid .k a ↔ v = true) := by
  cases b with
  | false =>
    rw [deliver,encoded _ _ _ _ s (by simp)]
    simp only [choose,Bool.false_eq_true,if_false,Query,stage,atomized]
    exact iff_congr (Round.cutoff (fun _ z => z) h) Iff.rfl
  | true =>
    have t := shallow_every_round h
    have d : (choose true a).md ≤ 2 := Nat.le_trans (Nat.le_of_eq (Writer.depth (shallow a))) t.1
    rw [deliver,encoded _ _ _ _ s (fun _ => d),Query,stage,atomized]
    exact iff_congr ((Exact.number_iff F.bot (shallow a) true r).trans t.2.2) Iff.rfl

def returnQ (b : Bool) (d : Option Nat) (s : Word) : Word :=
  match Input.canonical s,d with
  | none,_ => []
  | some a,none => deliver b a a.md
  | some a,some r => if a.md ≤ r then deliver b a r else []

theorem bad (b v R) : ¬ lang b v R [] := by
  rintro ⟨r,a,t,_⟩
  have := (parseQ_iff ..).mpr t
  contradiction

theorem inverse_fixed (b v d s) :
    lang b v (fun r => r = d) (returnQ b (some d) s) ↔ Input.Fragment v d s := by
  cases e : Input.canonical s with
  | none =>
    simp only [returnQ,e]
    refine iff_of_false (bad _ _ _) ?_
    rintro ⟨a,t,_⟩
    rw [(Input.canonical_iff ..).mpr t] at e; contradiction
  | some a =>
    obtain rfl := (Input.canonical_iff ..).mp e
    simp only [returnQ,e]
    by_cases g : a.md ≤ d
    · rw [if_pos g,delivery a g _ _ (fun r => r = d) rfl]
      exact ⟨fun h => ⟨a,rfl,g,h⟩,by
        rintro ⟨u,t,_,p⟩; obtain rfl := Input.unique.mp t; exact p⟩
    · rw [if_neg g]
      apply iff_of_false (bad _ _ _)
      rintro ⟨u,t,k,_⟩; obtain rfl := Input.unique.mp t; contradiction

theorem inverse_uniform (b v s) :
    lang b v (fun _ => True) (returnQ b none s) ↔ Input.Language v s := by
  cases e : Input.canonical s with
  | none =>
    simp only [returnQ,e]
    refine iff_of_false (bad _ _ _) ?_
    rintro ⟨a,t,_⟩
    rw [(Input.canonical_iff ..).mpr t] at e; contradiction
  | some a =>
    obtain rfl := (Input.canonical_iff ..).mp e
    simp only [returnQ,e]
    rw [delivery a (Nat.le_refl _) _ _ (fun _ => True) trivial]
    exact ⟨fun h => ⟨a,rfl,h⟩,by
      rintro ⟨u,t,p⟩; obtain rfl := Input.unique.mp t; exact p⟩

theorem delivery_size (r : Nat) (a : WordQ) (b) :
    (deliver b a r).length ≤ r+1+Writer.budget (30*(Input.bits a).length+5) 1 := by
  have g : (Input.bits (choose b a)).length ≤ Writer.budget (30*(Input.bits a).length+5) 1 := by
    have z := Input.size a
    cases b
    · unfold Writer.budget; simp only [choose,Bool.false_eq_true,if_false]; omega
    · have h := Writer.fee_bound (a:=shallow a)
        (Nat.le_trans (shallow_every_round (Nat.le_refl a.md)).2.1
          (Nat.add_le_add_right (Nat.mul_le_mul_left 30 z) 5)) (Nat.le_refl 1)
      exact Nat.le_trans h.1 h.2
  simp only [deliver,pair,List.length_append,List.length_replicate,List.length_cons]
  omega

theorem return_size (b : Bool) : ∃ B, Polynomial B ∧ ∀ s d,
    (returnQ b d s).length ≤ B (s.length+d.getD 0) := by
  have q := ((Polynomial.const 30).mul Polynomial.base).add (Polynomial.const 5)
  refine ⟨_,(Polynomial.base.add (Polynomial.const 1)).add (Writer.budget_poly q
    (Polynomial.const 1)),fun s d => ?_⟩
  cases e : Input.canonical s with
  | none => simp [returnQ,e]
  | some a =>
    obtain rfl := (Input.canonical_iff ..).mp e
    cases d with
    | none =>
      simpa only [returnQ,e,Option.getD,Nat.add_zero] using Nat.le_trans (delivery_size a.md a b)
        (Nat.add_le_add_right (Nat.succ_le_succ (Nat.le_trans (depth_len a) (Input.size a))) _)
    | some d =>
      simp only [returnQ,e,Option.getD]
      split
      · refine Nat.le_trans (delivery_size d a b) (Nat.add_le_add (by omega) ?_)
        have t := Nat.le_add_right (Input.bits a).length d
        unfold Writer.budget Writer.allowance
        with_reducible repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul
      · exact Nat.zero_le _
end IK.Classification
