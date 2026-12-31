import IK.DictScan
/-! Compiled dictionary pass for tree syntax. The source stream has
one delimited word per token. An atom holds a one followed by its
arbitrary name. A constructor holds a zero followed by its tag. -/
namespace IK.Resource.Stack.Code.Dict
open F

def tokens : F Word → List Word
 | .atom x => [true::x]
 | .bot => [[false,false,false,true]]
 | .conj a b => [false,false,true,false]::tokens a ++ tokens b
 | .disj a b => [false,false,true,true]::tokens a ++ tokens b
 | .impl a b => [false,true,false,false]::tokens a ++ tokens b
 | .box a => [false,true,false,true]::tokens a
 | .dia a => [false,true,true,false]::tokens a

theorem pack_append (l r : List Word) : pack (l++r) = pack l ++ pack r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,pack,pack,ih]
    simp [pair,frame]

def key (t : Word) : Word :=
  if t.head? = some true then pair t.tail [] else []

theorem keep : Poly (scan (fun _ t => key t)) := by
  apply scan_poly
  apply Realizes.cases (a:=fun b s => if b = some true then pair (right s).tail [] else [])
    Realizes.identity.snd
  intro b
  by_cases e : b = some true
  · simp only [e,if_true]; exact Realizes.identity.snd.tail.pairOf (.const [])
  · simp only [e,if_false]; exact .const []

theorem keys (a : F Word) : (tokens a).flatMap key = pack (Writer.names a) := by
  induction a with
  | atom x => simp [tokens,key,Writer.names,pack]
  | bot => rfl
  | _ =>
    simp only [tokens,List.cons_append,List.flatMap_cons,List.flatMap_append,Writer.names,pack_append, *]
    rfl

def symbol (w t : Word) : Word :=
  if t.head? = some true then Dict.atom (pair t.tail (scan (fun _ s => key s) w)) else t.tail

theorem run : Poly (scan symbol) := by
  apply scan_poly
  apply Realizes.cases (a:=fun b s =>
    if b = some true then Dict.atom (pair (right s).tail (scan (fun _ t => key t) (left s)))
    else (right s).tail) Realizes.identity.snd
  intro b
  by_cases e : b = some true
  · simp only [e,if_true]
    exact (Realizes.identity.snd.tail.pairOf (Realizes.identity.fst.compose keep)).compose
      (Index.atom search_poly)
  · simp only [e,if_false]; exact Realizes.identity.snd.tail

theorem translates (a : F Word) (w : Word) (l : List Word)
    (h : scan (fun _ t => key t) w = pack l) :
    (tokens a).flatMap (symbol w) = Input.bits (a.rename (fun x => Writer.find x l)) := by
  induction a with
  | atom x => simp [tokens,symbol,h,rename]
  | bot => rfl
  | _ =>
    simp only [tokens,List.cons_append,List.flatMap_cons,List.flatMap_append,rename,Input.bits, *]
    rfl

theorem correct (a : F Word) :
    scan symbol (pack (tokens a)) = Writer.print a := by
  rw [scanned,translates a _ (Writer.names a) (by rw [scanned]; exact keys a)]
  rfl

theorem transducer :
    ∃ f, TapeCost 0 f ∧ ∀ a : F Word, f (pack (tokens a)) = Input.bits (Writer.number a) :=
  ⟨_,run.tape,correct⟩
end IK.Resource.Stack.Code.Dict
