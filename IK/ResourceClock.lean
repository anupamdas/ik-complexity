import IK.ResourceClasses
/-!
Constructing the tower height by an actual finite stack program.
The control stores only the fixed number of remaining exponentiations.
Every data bit causes a doubling of the unary accumulator. The output
bits are placed back on the input track.
-/
namespace IK.Resource.Clock
open Stack Machine Profiles
inductive Reg where
  | data | acc | tmp
deriving DecidableEq

inductive Phase where
  | start | run | pump | first | second | restore | store | pour | emit
deriving DecidableEq

abbrev Ctrl (k : Nat) := Fin (k+1) × Phase
variable {k : Nat}

def regs : List Reg := [.data,.acc,.tmp]
def phases : List Phase := [.start,.run,.pump,.first,.second,.restore,.store,.pour,.emit]
def halt : Ctrl k → Option Bool
 | (i,.start) => if i.val = 0 then some true else none
 | _ => none

def prev (i : Fin (k+1)) : Fin (k+1) := ⟨i.val-1,by omega⟩
def update : Ctrl k → Column Reg → Ctrl k × Cmd Reg
 | (i,.start), _ => ((i,.run),.acc,some true)
 | (i,.run), z => ((i,if (z .data).isSome then .pump else .pour),.data,none)
 | (i,.pump), z => ((i,if (z .acc).isSome then .first else .restore),.acc,none)
 | (i,.first), _ => ((i,.second),.tmp,some true)
 | (i,.second), _ => ((i,.pump),.tmp,some true)
 | (i,.restore), z => ((i,if (z .tmp).isSome then .store else .run),.tmp,none)
 | (i,.store), _ => ((i,.restore),.acc,some true)
 | (i,.pour), z => (if (z .acc).isSome then (i,.emit) else (prev i,.start),.acc,none)
 | (i,.emit), _ => ((i,.pour),.data,some true)

def machine (k : Nat) : Program (Ctrl k) Reg where
  states := cross Prod.mk (List.finRange (k+1)) phases
  allQ := by
    rintro ⟨i,p⟩
    exact cross_mem Prod.mk (List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_finRange]; rfl⟩) (by cases p <;> simp [phases])
  regs := regs
  allR := by intro r; cases r <;> simp [regs]
  init := (Fin.last k,.start)
  input := .data
  stop := halt
  next := update

def mem (w : Word) (a t : Nat) : Store Reg
 | .data => w
 | .acc => List.replicate a true
 | .tmp => List.replicate t true

def Path (q : Ctrl k) (s : Store Reg) (n : Nat) (r : Ctrl k) (y : Store Reg) :=
  ∀ N, (∀ reg, (s reg).length + n ≤ N) →
    ∀ j b z, (machine k).Runs N r y j b z → (machine k).Runs N q s (n+j) b z

variable {q r p : Ctrl k} {s y x : Store Reg} {n m : Nat}

theorem Path.one {c} (h : halt q = none) (g : update q (read s 0) = (p,c)) (e : edit s c = y) :
    Path q s 1 p y := by
  intro N v j b z w
  rw [Nat.add_comm]
  subst y
  exact .step (fun r => Nat.le_trans (Nat.le_succ _) (v r)) h g w

/-- A trace also transports the height invariant forward. -/
structure Span (q : Ctrl k) (s : Store Reg) (n : Nat) (r : Ctrl k) (y : Store Reg) : Prop where
  path : Path q s n r y
  growth : ∀ B, short s B → short y (B+n)

theorem Span.one (q : Ctrl k) (s : Store Reg) {c : Cmd Reg} (h : halt q = none)
    (g : update q (read s 0) = (p,c)) (e : edit s c = y) : Span q s 1 p y := by
  refine ⟨Path.one h g e,fun B u => ?_⟩
  rw [← e]; exact Program.move_bound u c

theorem Span.add (a : Span q s n p x) (b : Span p x m r y) : Span q s (n+m) r y := by
  refine ⟨?_,fun B u => ?_⟩
  · intro N v j c z h
    rw [Nat.add_assoc]
    apply a.path N (fun reg => by have := v reg; omega)
    apply b.path N _ j c z h
    intro reg
    have e := a.growth (N-(n+m)) (fun reg => by have := v reg; omega) reg
    have := v reg
    omega
  · rw [← Nat.add_assoc]; exact b.growth _ (a.growth _ u)

theorem Span.change (a : Span q s n r y) (e : n = m) : Span q s m r y := e ▸ a

variable (i : Fin (k+1))
theorem restore (w : Word) (a t : Nat) :
    Span (i,.restore) (mem w a t) (2*t+1) (i,.run) (mem w (a+t) 0) := by
  induction t generalizing a with
  | zero =>
    exact Span.one _ _ (c:=(.tmp,none)) rfl rfl (by funext r; cases r <;> rfl)
  | succ t ih =>
    have u : Span (i,.restore) (mem w a (t+1)) 1 (i,.store) (mem w a t) :=
      Span.one _ _ (c:=(.tmp,none)) rfl (by simp [update,Stack.read,mem,List.replicate_succ])
        (by funext r; cases r <;> simp [edit,mem,List.replicate_succ])
    have v : Span (i,.store) (mem w a t) 1 (i,.restore) (mem w (a+1) t) :=
      Span.one _ _ (c:=(.acc,some true)) rfl rfl (by funext r; cases r <;> simp [edit,mem,List.replicate_succ])
    rw [show a+(t+1)=a+1+t by omega]
    exact ((u.add v).add (ih _)).change (by omega)

theorem pump (w : Word) (a t : Nat) :
    Span (i,.pump) (mem w a t) (3*a+1) (i,.restore) (mem w 0 (t+2*a)) := by
  induction a generalizing t with
  | zero =>
    exact Span.one _ _ (c:=(.acc,none)) rfl rfl (by funext r; cases r <;> rfl)
  | succ a ih =>
    have u : Span (i,.pump) (mem w (a+1) t) 1 (i,.first) (mem w a t) :=
      Span.one _ _ (c:=(.acc,none)) rfl (by simp [update,Stack.read,mem,List.replicate_succ])
        (by funext r; cases r <;> simp [edit,mem,List.replicate_succ])
    have v : Span (i,.first) (mem w a t) 1 (i,.second) (mem w a (t+1)) :=
      Span.one _ _ (c:=(.tmp,some true)) rfl rfl (by funext r; cases r <;> simp [edit,mem,List.replicate_succ])
    have z : Span (i,.second) (mem w a (t+1)) 1 (i,.pump) (mem w a (t+2)) :=
      Span.one _ _ (c:=(.tmp,some true)) rfl rfl (by funext r; cases r <;> simp [edit,mem,List.replicate_succ])
    rw [show t+2*(a+1)=t+2+2*a by omega]
    exact (((u.add v).add z).add (ih _)).change (by omega)
end IK.Resource.Clock
