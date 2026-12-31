import IK.PrintWriter
import IK.ResourceCompiled
/-! Composition with the machine-to-square generator and verified
unary clock. These bounds count word operations of the construction,
not transition counts of a stack or single-tape implementation of
the formula generator. -/
namespace IK.Print
open F Resource Stack Machine Profiles Rank.Board
variable {γ Q σ : Type} [DecidableEq γ] [DecidableEq Q] [DecidableEq σ]

/-- Return the unguarded and the guarded/flattened binary outputs.
Both use the same materialised ranked formula. -/
def render (B : Tile.Square γ) (m d : Nat) : Run (Word × Word) :=
  let a := compile B m d
  let w := direct a.out
  let z := transitive a.out
  ⟨(w.out,z.out),a.steps+w.steps+z.steps⟩
def renderCost (n) := cost n + writerCost (allowance n) 1 + transCost (allowance n)
theorem render_poly : Polynomial renderCost :=
  (cost_poly.add (writer_poly polynomial (Polynomial.const 1))).add (trans_poly polynomial)
theorem render_spec (B : Tile.Square γ) {m d n} (u : m ≤ n) (v : d ≤ n) (w : entries B ≤ n) :
    let a := compiler.emit B m d
    (render B m d).out = (Writer.print a,Writer.print (flat (guard 0 a))) ∧
    (render B m d).steps ≤ renderCost n ∧
    (render B m d).out.1.length+(render B m d).out.2.length ≤ (render B m d).steps := by
  obtain ⟨e,h⟩ := compiled B u v w
  have t : (compiler.emit B m d).len ≤ allowance n :=
    upper B _ _ _ u v (by unfold entries at w; omega)
  obtain ⟨f,x,y⟩ := direct_spec _ t
  obtain ⟨g,i,j⟩ := transitive_spec _ t
  unfold render; dsimp only
  rw [e]
  exact ⟨Prod.ext f g,Nat.add_le_add (Nat.add_le_add h x) i,
    Nat.add_le_add (Nat.le_trans y (Nat.le_add_left _ _)) j⟩

variable (D : Device Q σ) (v : Bool)
def run (k : Nat) (height : Word → Run Nat) (w : Word) : Run (Word × Word) :=
  let b := (D.chosen v).generate k (w.map D.code)
  let h := height w
  let p := render b.table b.parameter.length h.out
  ⟨p.out,16*(w.length+1)+b.steps+h.steps+p.steps⟩

def sameOutput (k : Nat) (d : Nat → Nat) (w : Word) :=
  (compiler.direct D v k d w,compiler.flatMap D v k d w)

theorem run_spec {k i} {d t : Nat → Nat} {h : Word → Run Nat}
    (b : Bound i d) (c : Bound i t)
    (e : ∀ w, (h w).out = d w.length ∧ (h w).steps ≤ t w.length) :
    ∃ B, Bound i B ∧ ∀ w,
      (run D v k h w).out = sameOutput D v k d w ∧
      (run D v k h w).steps ≤ B w.length ∧
      (run D v k h w).out.1.length+(run D v k h w).out.2.length ≤ (run D v k h w).steps := by
  let M := D.chosen v
  let n (j) := D.parameter v k j + d j + M.tableSize j
  have z : Bound i n := (((Bound.poly (D.parameter_poly v k) i).add b).add (Bound.poly M.table_poly i))
  have a := (Bound.const i 16).mul ((Bound.base i).add (Bound.const i 1))
  have g := ((a.add (Bound.poly (M.program_poly k) i)).add c).add (z.apply_poly render_poly)
  refine ⟨_,g,fun w => ?_⟩
  have l : entries (D.board v w) ≤ M.tableSize w.length := (D.table v w).2.2
  obtain ⟨r,p,q⟩ := render_spec (D.board v w) (m:=D.parameter v k w.length)
    (d:=d w.length) (n:=n w.length) (by unfold n; omega) (by unfold n; omega)
    (by unfold n; omega)
  obtain ⟨u,y,s⟩ := D.produce v k w
  obtain ⟨f,x⟩ := e w
  unfold run; dsimp only
  rw [y,u,f]
  exact ⟨r,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left s _) x) p,
    Nat.le_trans q (Nat.le_add_left _ _)⟩

def constantHeight (d : Nat) (_ : Word) : Run Nat := ⟨d,d+1⟩
def timedHeight (i : Nat) (w : Word) : Run Nat :=
  ⟨(Clock.unary i w).length,Clock.price i w.length+16*((Clock.unary i w).length+1)⟩

theorem at_fixed (d k) :
    ∃ B, Bound 0 B ∧ ∀ w,
      (run D v k (constantHeight d) w).out = sameOutput D v k (fun _ => d) w ∧
      (run D v k (constantHeight d) w).steps ≤ B w.length ∧
      (run D v k (constantHeight d) w).out.1.length+(run D v k (constantHeight d) w).out.2.length ≤
        (run D v k (constantHeight d) w).steps :=
  run_spec D v (Bound.const 0 d) (Bound.const 0 (d+1)) (fun _ => ⟨rfl,Nat.le_refl _⟩)

theorem at_clock (i) (p : 0 < i) :
    TapeCost i (Clock.unary i) ∧ ∃ B, Bound i B ∧ ∀ w,
      (run D v 0 (timedHeight i) w).out = sameOutput D v 0 (Schema.height i) w ∧
      (run D v 0 (timedHeight i) w).steps ≤ B w.length ∧
      (run D v 0 (timedHeight i) w).out.1.length+(run D v 0 (timedHeight i) w).out.2.length ≤
        (run D v 0 (timedHeight i) w).steps := by
  have h : Bound i (Schema.height i) := ⟨_,Polynomial.base,fun _ => Nat.le_refl _⟩
  have t : Bound i (Clock.price i) :=
    (Bound.const i i).mul (((Bound.const i 12).mul h).add (Bound.const i 3))
  refine ⟨Clock.tape i p,run_spec D v h
    (t.add ((Bound.const i 16).mul (h.add (Bound.const i 1)))) ?_⟩
  intro w; simp [timedHeight,Clock.unary,Schema.height]

variable {L : Binary}
theorem fixed_output {d p} (s : D.Space L (fun n => tower (p n) (d+1))) (u : Polynomial p) :
    ∃ k B, Bound 0 B ∧ ∀ w,
      (Input.Fragment v (d+1) (run D v k (constantHeight d) w).out.1 ↔ L w) ∧
      (run D v k (constantHeight d) w).steps ≤ B w.length := by
  obtain ⟨k,e⟩ := D.fixed v s u
  obtain ⟨B,h,t⟩ := at_fixed D v d k
  refine ⟨k,B,h,fun w => ⟨?_,(t w).2.1⟩⟩
  rw [(t w).1]; exact compiler.fragment D v k d e w

theorem clocked_output {j p} (s : D.Time L (fun n => tower 1 (tower (p n) j+1)))
    (u : Polynomial p) :
    ∃ i B, Bound i B ∧ TapeCost i (Clock.unary i) ∧ ∀ w,
      (Input.Language v (run D v 0 (timedHeight i) w).out.1 ↔ L w) ∧
      (∀ J, J ≠ .k → (Writer.Target J v 2 (run D v 0 (timedHeight i) w).out.2 ↔ L w)) ∧
      (run D v 0 (timedHeight i) w).steps ≤ B w.length := by
  obtain ⟨i,p,e⟩ := Schema.timed_grid D v s u
  obtain ⟨c,B,h,t⟩ := at_clock D v i p
  refine ⟨i,B,h,c,fun w => ⟨?_,?_,(t w).2.1⟩⟩
  · rw [(t w).1]; exact compiler.lower D v 0 _ e w
  · rw [(t w).1]; exact fun J j => compiler.transitive D v 0 _ e j w
end IK.Print
