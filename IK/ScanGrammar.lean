import IK.StackParameters
/-!
Validation of the actual binary formula language by a streaming parser.
The pending stack records the remaining modal budget at each outstanding
operand, in prefix order. The digit state permits termination immediately
for index zero, or just after a one in the most significant place. This
rejects redundant high zero bits.
-/
namespace IK.Resource.Scan
open F Input Stack

inductive Mode where
  | start
  | one (a : Bool)
  | two (a b : Bool)
  | digit (last : Bool)
  | payload
deriving DecidableEq, Repr

abbrev Pending := List Nat
abbrev State := Option (Mode × Pending)
abbrev atMode (m : Mode) (l : Pending) : State := some (m,l)
abbrev start (l) := atMode .start l
abbrev done := start []

def descend : Pending → State
 | (d+1)::l => start (d::l)
 | _ => none

def applyTag : Bool → Bool → Bool → Pending → State
 | _,_,_,[] => none
 | false,false,false,_::l => atMode (.digit true) l
 | false,false,true,_::l => start l
 | false,true,_,d::l | true,false,false,d::l => start (d::d::l)
 | true,false,true,s | true,true,false,s => descend s
 | true,true,true,_ => none

def step : State → Bool → State
 | none,_ => none
 | some (.start,l),b => atMode (.one b) l
 | some (.one a,l),b => atMode (.two a b) l
 | some (.two a b,l),c => applyTag a b c l
 | some (.digit _,l),false => atMode .payload l
 | some (.digit g,l),true => if g then start l else none
 | some (.payload,l),b => atMode (.digit b) l

def run (w : Word) (q : State) := w.foldl step q
def accepts (d : Nat) (w : Word) := run w (start [d]) = done

@[simp] theorem run_nil (q) : run [] q = q := rfl
@[simp] theorem run_cons (b w q) : run (b::w) q = run w (step q b) := rfl
theorem run_append (x y q) : run (x++y) q = run y (run x q) := List.foldl_append
@[simp] theorem reject (w) : run w none = none := by
  induction w <;> simp [step, *]

theorem digits_run (n : Nat) (s : Word) (l : Pending) (g : Bool) (h : n = 0 → g = true) :
    run (digits n ++ s) (atMode (.digit g) l) = run s (start l) := by
  rw [digits.eq_1 n]
  split
  · next e => rw [h e]; rfl
  · next e =>
    exact digits_run (n/2) s l _ (by simp; omega)
termination_by n
decreasing_by omega

theorem digits_cons (n : Nat) (b : Bool) (e : n = 0 → b = true) :
    digits (2*n+(if b then 1 else 0)) = false::b::digits n := by
  have t : 2*n+(if b then 1 else 0) ≠ 0 := by cases b <;> simp_all <;> omega
  rw [digits,if_neg t]
  have z : (2*n+(if b then 1 else 0))/2 = n := by split <;> omega
  rw [z]
  cases b <;> simp

theorem digits_extract (w : Word) (l : Pending) (g : Bool)
    (h : run w (atMode (.digit g) l) = done) :
    ∃ n s, w = digits n ++ s ∧ (n = 0 → g = true) ∧ run s (start l) = done := by
  match w with
  | [] => simp [step,done,start,atMode] at h
  | [false] => simp [step,done,start,atMode] at h
  | true::s =>
    cases g with
    | false => change run s none = done at h; rw [reject] at h; contradiction
    | true => exact ⟨0,s,by rw [digits]; simp,fun _ => rfl,h⟩
  | false::b::s =>
    obtain ⟨n,t,rfl,e,a⟩ := digits_extract s l b h
    exact ⟨2*n+(if b then 1 else 0),t,by rw [digits_cons n b e]; rfl,by cases b <;> simp_all <;> omega,a⟩
end IK.Resource.Scan
