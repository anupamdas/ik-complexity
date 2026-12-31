import IK.ScanCorrect
/-!
Encode modes by unary tags and pending depths by a sequence of unary
fields. A transition looks at one tag and at most one depth field.
The empty word is reserved for rejection.
-/
namespace IK.Resource.Scan
open Stack Stack.Code

def pack : Pending → Word
 | [] => []
 | d::l => frame d (pack l)

def code : Mode → Nat
 | .start => 0
 | .one false => 1
 | .one true => 2
 | .two false false => 3
 | .two false true => 4
 | .two true false => 5
 | .two true true => 6
 | .digit false => 7
 | .digit true => 8
 | .payload => 9

def tag (m : Mode) (s : Word) := frame (code m) s
def encode : State → Word
 | none => []
 | some (m,l) => tag m (pack l)

def write (a b c : Bool) (s : Word) : Word :=
  if s = [] then [] else
    match a,b,c with
    | false,false,false => tag (.digit true) (rest s)
    | false,false,true => tag .start (rest s)
    | false,true,_ | true,false,false => tag .start (field s ++ false::s)
    | true,false,true | true,true,false =>
      if s.head? = some true then tag .start s.tail else []
    | true,true,true => []

def advance (c : Bool) : Mode → Word → Word
 | .start,s => tag (.one c) s
 | .one a,s => tag (.two a c) s
 | .two a b,s => write a b c s
 | .digit g,s => if c then if g then tag .start s else [] else tag .payload s
 | .payload,s => tag (.digit c) s

def handlers (b : Bool) :=
  [Mode.start,.one false,.one true,.two false false,.two false true,
    .two true false,.two true true,.digit false,.digit true,.payload].map (advance b)

def switch : List (Word → Word) → Word → Word
 | [],_ => []
 | _::_,[] => []
 | f::_,false::s => f s
 | _::l,true::s => switch l s

def update (s : Word) (b : Bool) := switch (handlers b) s

theorem dispatch (m : Mode) (b : Bool) (s) :
    update (tag m s) b = advance b m s := by
  rcases m with _|(_|_)|⟨_|_,_|_⟩|(_|_)|_ <;> rfl

theorem nonempty (n : Nat) (s) : frame n s ≠ [] := by simp [frame]

theorem tag_ok (a b c : Bool) (s : Pending) :
    write a b c (pack s) = encode (applyTag a b c s) := by
  cases s with
  | nil => simp [pack,write,applyTag,encode]
  | cons n s =>
    rw [pack,write.eq_def,if_neg (nonempty _ _)]
    cases a <;> cases b <;> cases c
    · simp [applyTag,encode]
    · simp [applyTag,encode]
    · rw [field_frame]; rfl
    · rw [field_frame]; rfl
    · rw [field_frame]; rfl
    · cases n <;> simp [applyTag,descend,frame,ones,pack,encode,List.replicate_succ]
    · cases n <;> simp [applyTag,descend,frame,ones,pack,encode,List.replicate_succ]
    · rfl

theorem sim (q : State) (b : Bool) : update (encode q) b = encode (step q b) := by
  rcases q with _|⟨m,l⟩
  · rfl
  · rw [encode,dispatch]
    cases m with
    | start | one | payload => rfl
    | two x y => exact tag_ok x y b l
    | digit g => cases g <;> cases b <;> rfl

theorem simulation (s q) : List.foldl update (encode q) s = encode (run s q) := by
  induction s generalizing q with
  | nil => rfl
  | cons b s ih => rw [List.foldl_cons,sim,ih,run_cons]

def accept : Word → Word
 | [false] => [true]
 | _ => []

theorem final (q : State) : accept (encode q) = if q = done then [true] else [] := by
  rcases q with _|⟨m,l⟩
  · rfl
  · rcases m with _|(_|_)|⟨_|_,_|_⟩|(_|_)|_ <;> try rfl
    cases l with
    | nil => rfl
    | cons n s =>
      change accept (false::frame n (pack s)) = []
      cases h : frame n (pack s)
      · exact False.elim (nonempty _ _ h)
      · rfl
end IK.Resource.Scan
