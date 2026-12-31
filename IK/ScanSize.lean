import IK.ScanEncode
/-! Prefix bounds hold even on truncated tags and noncanonical numerals. -/
namespace IK.Resource.Scan
open Stack Stack.Code

def Small (D k : Nat) : State → Prop
 | none => True
 | some (_,l) => l.length ≤ k ∧ ∀ x ∈ l, x ≤ D

variable {D k : Nat}
theorem small_tag {l : Pending} (e : l.length ≤ k) (v : ∀ x ∈ l, x ≤ D)
    (a b c) : Small D (k+1) (applyTag a b c l) := by
  cases l with
  | nil => simp [applyTag,Small]
  | cons n l =>
    simp only [List.length_cons] at e
    obtain ⟨p,h⟩ := List.forall_mem_cons.mp v
    cases a <;> cases b <;> cases c <;> cases n <;>
      simp only [applyTag,descend,Small,start,atMode,List.length_cons,List.forall_mem_cons,h] <;>
      repeat' first | trivial | assumption | apply And.intro | omega

theorem small_step {q} (e : Small D k q) (b) : Small D (k+1) (step q b) := by
  rcases q with _|⟨m,l⟩
  · trivial
  · obtain ⟨s,t⟩ := e
    have r (m) : Small D (k+1) (atMode m l) := ⟨Nat.le_succ_of_le s,t⟩
    cases m with
    | start | one | payload => exact r _
    | two a c => exact small_tag s t a c b
    | digit g => cases b <;> cases g <;> first | exact r _ | trivial

theorem small_run {q} (e : Small D k q) (s : Word) : Small D (k+s.length) (run s q) := by
  induction s generalizing q k with
  | nil => exact e
  | cons b s ih =>
    rw [List.length_cons,show k+(s.length+1) = k+1+s.length by omega,run_cons]
    exact ih (small_step e b)

theorem pack_size (l : Pending) (e : ∀ x ∈ l, x ≤ D) :
    (pack l).length ≤ l.length*(D+1) := by
  induction l with
  | nil => simp [pack]
  | cons n l ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp e
    have := ih t
    rw [pack,frame,List.length_append,length_ones,List.length_cons,List.length_cons,Nat.succ_mul]
    omega

theorem encoded_size {q} (e : Small D k q) :
    (encode q).length ≤ 10+k*(D+1) := by
  rcases q with _|⟨m,l⟩
  · exact Nat.zero_le _
  · obtain ⟨h,t⟩ := e
    have z := Nat.le_trans (pack_size l t) (Nat.mul_le_mul_right _ h)
    have u : code m ≤ 9 := by
      rcases m with _|(_|_)|⟨_|_,_|_⟩|(_|_)|_ <;> decide
    simp only [encode,tag,frame,List.length_append,length_ones,List.length_cons]; omega

theorem prefix_size {d} {s : Word} (e : d ≤ D) (v : s.length ≤ k) :
    (List.foldl update (encode (start [d])) s).length ≤ 10+(1+k)*(D+1) := by
  rw [simulation]
  have z : Small D 1 (start [d]) := ⟨Nat.le_refl _,by simpa using e⟩
  exact Nat.le_trans (encoded_size (small_run z s)) (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left v 1)) 10)
end IK.Resource.Scan
