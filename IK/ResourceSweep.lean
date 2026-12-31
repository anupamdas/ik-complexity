import IK.ResourceStacks
/-!
Compilation to the project's one-sided, single-head tape machine.
During push the displaced bit travels right. During pop the bit to be
copied back travels left. The first empty cell of the selected stack
ends the outward sweep, even if other stacks extend further.
-/
namespace IK.Resource.Stack
open Machine
variable {Q R : Type} [DecidableEq R]
namespace Program
variable (P : Program Q R)
def delta : State Q R → Letter R → Action (State Q R) (Letter R)
 | .active q, (m,x) =>
   match P.stop q with
   | some _ => ⟨.active q,(m,x),.stay⟩
   | none =>
     let (p,r,b) := P.next q x
     ⟨.sweep p r b,(true,x),.stay⟩
 | .sweep q r b, (m,x) =>
   let y := match b with | none => x | some _ => put x r b
   match x r with
   | some a => ⟨.sweep q r (b.map (fun _ => a)),(m,y),.right⟩
   | none => ⟨.back q r (if b.isSome then none else some none),(m,y),.stay⟩
 | .back q r b, (m,x) =>
   let y := match b with | none => x | some a => put x r a
   if m then ⟨.active q,(false,y),.stay⟩
   else ⟨.back q r (b.map (fun _ => x r)),(false,y),.left⟩

def machine (v : Bool) : TM (State Q R) (Letter R) where
  states := P.controls
  letters := P.symbols
  allStates := P.allControls
  allLetters := P.allSymbols
  start := .active P.init
  blank := (false,fun _ => none)
  universal := fun _ => false
  accepting := fun z => match z with | .active q => P.stop q == some v | _ => false
  delta := fun z x _ => P.delta z x

def code (b : Bool) : Letter R := (false,fun r => if r = P.input then some b else none)

theorem code_inj {b c : Bool} (h : P.code b = P.code c) : b = c := by
  simpa [code] using congrArg (fun z : Letter R => z.2 P.input) h

theorem code_live (b v) : P.code b ≠ (P.machine v).blank := by
  intro h; simpa [code,machine] using congrArg (fun z : Letter R => z.2 P.input) h

end Program

abbrev Cell (Q R : Type) := Config (State Q R) (Letter R)
def ready (q : Q) (s : Store R) : Cell Q R := ⟨.active q,0,fun j => (false,read s j)⟩

theorem initial_tape (P : Program Q R) (v) (w : Word) :
    (P.machine v).startAt (w.map P.code) = ready P.init (P.initial w) := by
  simp only [TM.startAt,ready,List.getElem?_map,Program.machine,Config.mk.injEq,true_and]
  funext i
  cases h : w[i]? with
  | none =>
    refine Prod.ext rfl ?_; funext r
    simp only [read,Program.initial]; split <;> simp [h]
  | some b =>
    refine Prod.ext rfl ?_; funext r
    simp only [read,Program.initial,Option.map,Option.getD,Program.code]; split <;> simp [h]

def mid (s : Store R) (c : Cmd R) (j : Nat) :=
  if c.2.isSome then read (edit s c) j else read s j

def carry (s : Store R) (c : Cmd R) : Nat → Option Bool
 | 0 => c.2
 | i+1 => if c.2.isSome then read s i c.1 else none

def fetch (s : Store R) (c : Cmd R) (i : Nat) :=
  if c.2.isSome then none else some (read s (i+1) c.1)

def out (q : Q) (s : Store R) (c : Cmd R) (i : Nat) : Cell Q R :=
  ⟨.sweep q c.1 (carry s c i),i,
   fun j => (decide (j = 0),if j < i then mid s c j else read s j)⟩
def ret (q : Q) (s : Store R) (c : Cmd R) (i : Nat) : Cell Q R :=
  ⟨.back q c.1 (fetch s c i),i,
   fun j => (decide (j = 0),if i < j then read (edit s c) j else mid s c j)⟩

variable (s : Store R) (c : Cmd R)

omit [DecidableEq R] in
theorem mark {i} (h : i ≤ (s c.1).length) : (carry s c i).isSome = c.2.isSome := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [carry,read,List.getElem?_eq_getElem (Nat.lt_of_succ_le h)]
    split <;> simp_all

theorem right_value {i} (h : i ≤ (s c.1).length) :
    (match carry s c i with | none => read s i | some _ => put (read s i) c.1 (carry s c i))
      = mid s c i := by
  have t := mark s c h
  rcases c with ⟨r,_|b⟩
  · simp only [mid,Option.isSome_none,Bool.false_eq_true,if_false]
    cases e : carry s (r,none) i <;> simp_all
  · have u : carry s (r,some b) i = read (edit s (r,some b)) i r := by
      cases i <;> simp [carry,read,edit]
    have z : ∃ a, carry s (r,some b) i = some a := by
      cases e : carry s (r,some b) i with
      | none => rw [e] at t; contradiction
      | some v => exact ⟨v,rfl⟩
    obtain ⟨a,e⟩ := z
    rw [e]
    simp only [mid,Option.isSome_some,if_true]
    funext j
    by_cases g : j = r
    · simpa [put,g,e] using u
    · simp [read,edit,put,g]

theorem left_value (i) :
    (match fetch s c i with | none => mid s c i | some b => put (mid s c i) c.1 b)
      = read (edit s c) i := by
  rcases c with ⟨r,_|b⟩
  · simp only [fetch,mid,Option.isSome_none,Bool.false_eq_true,if_false]
    funext j
    by_cases g : j = r <;> simp [put,edit,read,g]
  · rfl

theorem beyond {i} (h : (s c.1).length < i) :
    read s i = read (edit s c) i := by
  rcases c with ⟨r,_|b⟩ <;> funext j <;> by_cases g : j = r
  all_goals simp only at h
  all_goals simp [read,edit,g] <;> rw [List.getElem?_eq_none (by omega),
    List.getElem?_eq_none (by (try simp); omega)]

theorem fetch_prev (i) : (fetch s c (i+1)).map (fun _ => mid s c (i+1) c.1) = fetch s c i := by
  unfold fetch mid
  split <;> rfl
end IK.Resource.Stack
