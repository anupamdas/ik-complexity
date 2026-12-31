import IK.PrintFlatten
/-! Final binary output. Unlike the first numbering, this lookup can
compare entire guarded subtrees. Comparison costs are accumulated only
for the probes actually made. -/
namespace IK.Print
open F Resource Stack
variable {α β : Type}

theorem local_cost (g : α → Run (F β)) (a : F α) {c}
    (h : ∀ x ∈ Writer.names a, (g x).steps ≤ c) :
    (expand g a).steps ≤ (16+c)*a.len := by
  induction a with
  | atom x =>
    have := h x List.mem_cons_self
    simp only [expand,one,len,Nat.mul_one]; omega
  | bot => simp [expand,len]
  | box a i | dia a i =>
    have := i h; simp only [expand,one,len,Nat.mul_add,Nat.mul_one]; omega
  | conj a b i j | disj a b i j | impl a b i j =>
    have x := i (fun _ m => h _ (List.mem_append_left _ m))
    have y := j (fun _ m => h _ (List.mem_append_right _ m))
    simp only [expand,join,len,Nat.mul_add,Nat.mul_one]; omega

variable (cmp : α → α → Run Bool)
def locate (x : α) : List α → Run Nat
 | [] => ⟨0,2⟩
 | y::l =>
    let b := cmp x y
    if b.out then ⟨0,b.steps+8⟩ else
      let v := locate x l
      ⟨v.out+1,b.steps+8+v.steps⟩
theorem locate_ok [DecidableEq α] (c : ∀ x y, (cmp x y).out = decide (x=y)) (x) (l) :
    (locate cmp x l).out = Writer.find x l := by
  induction l with
  | nil => rfl
  | cons y l ih => by_cases t : x = y <;> simp [Writer.find,locate,c,t,ih]

theorem locate_cost {x k} (h : ∀ y, (cmp x y).steps ≤ k) (l) :
    (locate cmp x l).steps ≤ 2+l.length*(k+8) := by
  induction l with
  | nil => simp [locate]
  | cons y l ih =>
    have := h y
    rw [locate,List.length_cons,Nat.succ_mul]
    dsimp only; split <;> simp only <;> omega

/-- Dictionary construction, renaming and three-bit prefix writing.
Each output bit is charged sixteen operations, covering the shifts
and tests for the continuation-coded binary atom labels. -/
def write (a : F α) : Run Word :=
  let t := collect a []
  let b := expand (fun x => one atom (locate cmp x t.out)) a
  let s := Input.bits b.out
  ⟨s,t.steps+b.steps+16*(s.length+1)⟩

def writerCost (m c) :=
  12*m + (16+(2+m*(c+8)+16))*m+16*(Writer.budget m 1+1)
theorem write_spec [DecidableEq α] (a : F α) {m k}
    (c : ∀ x y, (cmp x y).out = decide (x=y))
    (h : ∀ x ∈ Writer.names a, ∀ y, (cmp x y).steps ≤ k) (e : a.len ≤ m) :
    (write cmp a).out = Writer.print a ∧ (write cmp a).steps ≤ writerCost m k ∧
    (write cmp a).out.length ≤ (write cmp a).steps := by
  let l := Writer.names a
  have t := collected a []
  have u : (collect a []).out = l := by rw [t.1,List.append_nil,vars_names]
  have z : l.length ≤ m := Nat.le_trans (Writer.count a) e
  have r : (expand (fun x => one atom (locate cmp x l)) a).out = Writer.number a :=
    renamed _ _ (by intro x; simp [one,locate_ok cmp c,l]) _
  have f := local_cost (fun x => one atom (locate cmp x l)) a
    (c:=2+m*(k+8)+16) (fun x g => Nat.add_le_add_right
      (Nat.le_trans (locate_cost cmp (h x g) l)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ z) _)) _)
  have w := Writer.fee_bound e (Nat.le_refl 1)
  have d : (Input.bits (Writer.number a)).length ≤ Writer.budget m 1 := Nat.le_trans w.1 w.2
  simp only [write,u,t.2,r]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ e)
    (Nat.le_trans f (Nat.mul_le_mul_left _ e)))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ d)),by omega⟩

def compareWord (x y : Nat) : Run Bool := ⟨decide (x=y),1⟩
def direct (a : F Nat) := write compareWord a
def transitive (a : F Nat) : Run Word :=
  let t := flatten a
  let s := write sameTree t.out
  ⟨s.out,t.steps+s.steps⟩

def transCost (m) := 1700*m+512+writerCost (72*m+10) (48*m)
theorem direct_spec (a : F Nat) {m} (e : a.len ≤ m) :
    (direct a).out = Writer.print a ∧ (direct a).steps ≤ writerCost m 1 ∧
    (direct a).out.length ≤ (direct a).steps :=
  write_spec compareWord a (fun _ _ => rfl) (fun _ _ _ => Nat.le_refl _) e

theorem transitive_spec (a : F Nat) {m} (e : a.len ≤ m) :
    (transitive a).out = Writer.print (flat (guard 0 a)) ∧ (transitive a).steps ≤ transCost m ∧
    (transitive a).out.length ≤ (transitive a).steps := by
  have l := guard_len 0 a
  have sz : (flat (guard 0 a)).len ≤ 72*m+10 :=
    Nat.le_trans (flat_length _) (by omega)
  have h : ∀ x ∈ Writer.names (flat (guard 0 a)), ∀ y, (sameTree x y).steps ≤ 48*m := by
    intro x g y
    have := subSize (flat_names _ g)
    exact Nat.le_trans (sameTree_spec x y).2 (by omega)
  obtain ⟨u,v,w⟩ := write_spec sameTree _ (fun x y => (sameTree_spec x y).1) h sz
  obtain ⟨b,t⟩ := flatten_ok a
  simp only [transitive,b]
  exact ⟨u,Nat.add_le_add (by omega) v,by omega⟩

theorem writer_poly {f g} (a : Polynomial f) (b : Polynomial g) :
    Polynomial (fun n => writerCost (f n) (g n)) :=
  let c := Polynomial.const
  let z := (((c 2).add (a.mul (b.add (c 8)))).add (c 16))
  let v := (c 16).mul ((Writer.budget_poly a (c 1)).add (c 1))
  (((c 12).mul a).add (((c 16).add z).mul a)).add v
theorem trans_poly {f} (a : Polynomial f) : Polynomial (fun n => transCost (f n)) :=
  let c := Polynomial.const
  (((c 1700).mul a).add (c 512)).add
    (writer_poly (((c 72).mul a).add (c 10)) ((c 48).mul a))
end IK.Print
