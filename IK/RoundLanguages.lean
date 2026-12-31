import IK.BoardLinear
import IK.ExactBinary
/-! Ordinary binary inputs to the two round problems. The budget precedes
the formula, in unary with a zero delimiter. For the transitive case we
may restrict the formula on input to modal depth at most two. -/
namespace IK.Classification
open Resource Resource.Schema Resource.Stack IPC Established Round
abbrev WordQ := F Nat

def pair (r : Nat) (a : WordQ) : Word := List.replicate r true ++ (false :: Input.bits a)
theorem unique {r s : Nat} {a b : WordQ} (h : pair r a = pair s b) : r = s ∧ a = b := by
  induction r generalizing s with
  | zero =>
    cases s with
    | zero => exact ⟨rfl,Input.unique.mp (List.cons.inj h).2⟩
    | succ s => simp [pair,List.replicate_succ] at h
  | succ r ih =>
    cases s with
    | zero => simp [pair,List.replicate_succ] at h
    | succ s =>
      simp only [pair,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      have g := ih (s:=s) h
      exact ⟨congrArg Nat.succ g.1,g.2⟩

def lang (b v : Bool) (R : Nat → Prop) (s : Word) :=
  ∃ (r : Nat) (a : WordQ), pair r a = s ∧ R r ∧ (b = true → a.md ≤ 2) ∧ Query b v a r

theorem encoded (b v : Bool) (R : Nat → Prop) (a : WordQ) {r} (t : R r)
    (g : b = true → a.md ≤ 2) : lang b v R (pair r a) ↔ Query b v a r := by
  refine ⟨?_,fun e => ⟨r,a,rfl,t,g,e⟩⟩
  rintro ⟨s,c,h,_,_,e⟩
  obtain ⟨rfl,rfl⟩ := unique h
  exact e

def choose (b : Bool) (a : WordQ) := if b then Writer.number (shallow a) else a

theorem choose_spec {v x a r} (t : Image a r v x) (b : Bool) :
    (choose b a).len ≤ 30*a.len+5 ∧ (b = true → (choose b a).md ≤ 2) ∧
    (Query b v (choose b a) r ↔ x) := by
  cases b with
  | false => exact ⟨by simp [choose]; omega,by simp,t.plain⟩
  | true =>
    have e := Exact.number_iff F.bot (shallow a) true r
    have j : Query true v (Writer.number (shallow a)) r ↔ Query true v (shallow a) r := by
      unfold Query stage
      rw [atomized,atomized,e]
    exact ⟨by simpa only [choose,if_true,Writer.number,Select.re_len] using t.compressed_size,
      fun _ => Nat.le_trans (Nat.le_of_eq (Writer.depth _)) t.compressed_depth,j.trans t.compressed⟩

theorem chosen {L : Resource.Binary} {i v} (b : Bool) {R : Nat → Prop}
    {f : Word → F Nat} {r : Word → Nat} {B : Nat → Nat} (h : Bound i B)
    (p : ∀ w, (f w).len ≤ B w.length ∧ Image (f w) (r w) v (L w)) (t : ∀ w, R (r w)) :
    Sized i L (lang b v R) := by
  have z := ((Bound.const i 30).mul h).add (Bound.const i 5)
  have e := z.apply_poly (Writer.budget_poly Polynomial.base (Polynomial.const 1))
  refine ⟨fun w => pair (r w) (Writer.number (choose b (f w))),_,
    (h.add (Bound.const i 1)).add e,fun w => ?_⟩
  obtain ⟨u,m⟩ := p w
  obtain ⟨a,g,k⟩ := choose_spec m b
  have y := Nat.le_trans a (Nat.add_le_add_right (Nat.mul_le_mul_left 30 u) 5)
  have d := Nat.le_trans (depth_len (f w)) u
  rw [m.depth] at d
  have j := Exact.number_iff 0 (choose b (f w)) b (r w)
  have l := Writer.fee_bound y (Nat.le_refl 1)
  constructor
  · rw [encoded _ _ _ _ (t w) (by intro q; rw [Writer.depth]; exact g q)]
    unfold Query stage at k ⊢
    rw [atomized,j,← atomized (Uniform.pitts _)]
    exact k
  · have := Nat.le_trans l.1 l.2
    simp only [pair,List.length_append,List.length_replicate,List.length_cons,Writer.print] at *
    omega

theorem fixed_tests {L : Resource.Binary} {d} (v b : Bool) (h : ExponentialSpace d L) :
    Sized 0 L (lang b v (fun r => r = d)) := by
  obtain ⟨f,B,h,t⟩ := fixed_images v h
  exact chosen b (r:=fun _ => d) h t (fun _ => rfl)

theorem tower_tests {L : Resource.Binary} (v b : Bool) (h : TowerTime L) :
    ∃ i, Sized i L (lang b v (fun _ => True)) := by
  obtain ⟨k,f,B,h,_,t⟩ := tower_images v h
  exact ⟨k,chosen b (r:=fun w => (Clock.unary k w).length+1) h t (fun _ => trivial)⟩
end IK.Classification
