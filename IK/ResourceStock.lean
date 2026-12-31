import IK.ResourceParsing
/-! Intern all subformulas before entering the indexed search.
The comparison loop uses binary spellings. The resulting identifiers
are positions in the list. Repeated occurrences share one position. -/
namespace IK.Resource.Input
open Profiles Diagram Probe F
abbrev Formula := F Nat

def eqBits (a b : Formula) :=
  zipEq (fun x y => Probe.atom (x == y)) (bits a) (bits b)
@[simp] theorem eqBits_spec (a b : Formula) : (eqBits a b).ans = true ↔ a = b :=
  (zip_spec (fun _ _ _ _ => by simp)).trans unique

theorem eqBits_time (a b : Formula) : (eqBits a b).ticks ≤ 2*(bits a).length+1 := by
  unfold eqBits
  generalize bits a = l
  generalize bits b = s
  induction l generalizing s with
  | nil => cases s <;> simp [zipEq,Probe.atom]
  | cons x l ih =>
    cases s with
    | nil => simp [zipEq,Probe.atom]
    | cons y s =>
      have := ih s
      simp only [zipEq,Probe.atom,both,List.length_cons] at this ⊢; omega

def intern : List Formula → Batch Formula
 | [] => ⟨[],1⟩
 | a::l =>
    let r := intern l
    let h := Probe.some r.out (eqBits a)
    ⟨if h.ans then r.out else a::r.out,r.ticks+h.ticks+2⟩

theorem intern_out (l : List Formula) : (intern l).out = Shared.uniq l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [intern,Shared.uniq,ih,ans_some]

theorem intern_len (l : List Formula) : (intern l).out.length ≤ l.length := by
  rw [intern_out]
  exact nodup_le (Shared.once l) (fun _ m => (Shared.mem ..).mp m)

def rowFee (n : Nat) := n*(2*n+2)+3
def stockFee (n : Nat) := n*rowFee n+1
theorem intern_time {l : List Formula} {n : Nat} (e : l.length ≤ n)
    (u : ∀ a ∈ l, (bits a).length ≤ n) : (intern l).ticks ≤ l.length * rowFee n + 1 := by
  induction l with
  | nil => simp [intern]
  | cons a l ih =>
    rw [List.length_cons] at e
    obtain ⟨v,t⟩ := List.forall_mem_cons.mp u
    have r := ih (by omega) t
    have c := Nat.le_trans (intern_len l) (show l.length ≤ n by omega)
    have h := Nat.le_trans (some_time (f:=eqBits a)
      (fun b _ => Nat.le_trans (eqBits_time a b) (show 2*(bits a).length+1 ≤ 2*n+1 by omega)))
      (timed c _)
    change (Probe.some (intern l).out (eqBits a)).ticks ≤ n*(2*n+2)+1 at h
    rw [intern,List.length_cons,Nat.succ_mul l.length]
    unfold rowFee at r ⊢
    simp only
    omega

def table (a : Formula) := intern a.subs
theorem sub_count (a : Formula) : a.subs.length = a.len := by
  induction a <;> simp [subs,len, *] <;> omega
theorem table_out (a : Formula) : (table a).out = Shared.stock a := intern_out _
theorem table_time (a : Formula) : (table a).ticks ≤ stockFee (bits a).length := by
  have t := size a
  have e : a.subs.length ≤ (bits a).length := by rw [sub_count]; exact t
  exact Nat.le_trans (intern_time e (fun _ m => sub_bits m)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ e))

def idOf (a b : Formula) := (table a).out.idxOf b

theorem number {a b : Formula} (h : b ∈ a.subs) :
    idOf a b < (table a).out.length ∧ (table a).out[idOf a b]? = Option.some b := by
  have t : b ∈ (table a).out := by rw [table_out]; exact (Shared.mem ..).mpr h
  refine ⟨List.idxOf_lt_length t,?_⟩
  unfold idOf
  generalize (table a).out = l at t ⊢
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases v : p = b
    · subst p; simp
    · have r := (List.mem_cons.mp t).resolve_left (Ne.symm v)
      have ne : (p == b) = false := beq_eq_false_iff_ne.mpr v
      rw [List.idxOf_cons,ne]; exact ih r

theorem injective {a b c : Formula} (h : b ∈ a.subs) (k : c ∈ a.subs) :
    idOf a b = idOf a c ↔ b = c := by
  constructor
  · intro j
    have t := (number h).2
    rw [j,(number k).2] at t
    exact (Option.some.inj t).symm
  · exact congrArg _
end IK.Resource.Input
