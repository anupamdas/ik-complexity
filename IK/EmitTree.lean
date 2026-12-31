import IK.EmitRange
import IK.BoardSchema
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select
variable {X α β γ : Type} {e : X → Word} {c : α → Word} {k : β → Word}
  {l : X → List β} {a b : X → F α} {f : X → β → F α}

def Tree (e : X → Word) (c : α → Word) (a : X → F α) :=
  W e (fun x => stream (a x) c)
def token (q : Word) := pair q []
theorem delimit (t l : Word) : pair t l = token t ++ l := by simp [token,pair,frame]

@[simp] theorem stream_atom (x : α) : stream (atom x) c = token (true::c x) := rfl
@[simp] theorem stream_bot : stream (bot : F α) c = token [false,false,false,true] := rfl
@[simp] theorem stream_conj (a b : F α) :
    stream (conj a b) c = token [false,false,true,false] ++ (stream a c ++ stream b c) := by
  simp [stream,rename,tokens,pack,pack_append]; exact delimit .. 
@[simp] theorem stream_disj (a b : F α) :
    stream (disj a b) c = token [false,false,true,true] ++ (stream a c ++ stream b c) := by
  simp [stream,rename,tokens,pack,pack_append]; exact delimit ..
@[simp] theorem stream_impl (a b : F α) :
    stream (impl a b) c = token [false,true,false,false] ++ (stream a c ++ stream b c) := by
  simp [stream,rename,tokens,pack,pack_append]; exact delimit ..
@[simp] theorem stream_box (a : F α) :
    stream (box a) c = token [false,true,false,true] ++ stream a c := delimit ..
@[simp] theorem stream_dia (a : F α) :
    stream (dia a) c = token [false,true,true,false] ++ stream a c := delimit ..

theorem Tree.const (v : F α) : Tree e c (fun _ => v) := W.const _
theorem Tree.atom {f : X → α} (p : W e (fun x => c (f x))) :
    Tree e c (fun x => F.atom (f x)) := (p.cons true).both (W.const [])
theorem Tree.both (p : Tree e c a) (q : Tree e c b) :
    Tree e c (fun x => conj (a x) (b x)) :=
  ((W.const _).append (W.append p q)).congr (by intro x; exact (stream_conj ..).symm)
theorem Tree.either (p : Tree e c a) (q : Tree e c b) :
    Tree e c (fun x => disj (a x) (b x)) :=
  ((W.const _).append (W.append p q)).congr (by intro x; exact (stream_disj ..).symm)
theorem Tree.arr (p : Tree e c a) (q : Tree e c b) :
    Tree e c (fun x => impl (a x) (b x)) :=
  ((W.const _).append (W.append p q)).congr (by intro x; exact (stream_impl ..).symm)
theorem Tree.box (p : Tree e c a) : Tree e c (fun x => F.box (a x)) :=
  ((W.const _).append p).congr (by intro x; exact (stream_box ..).symm)
theorem Tree.dia (p : Tree e c a) : Tree e c (fun x => F.dia (a x)) :=
  ((W.const _).append p).congr (by intro x; exact (stream_dia ..).symm)
theorem Tree.weaken (p : Tree e c a) : Tree (extend e k) c (fun z => a z.1) :=
  W.weaken p
theorem Tree.congr (p : Tree e c a) (t : ∀ x, a x = b x) : Tree e c b :=
  funext t ▸ p
theorem Tree.branch {r : X → Prop} [DecidablePred r] (t : B e r) (p : Tree e c a)
    (q : Tree e c b) : Tree e c (fun x => if r x then a x else b x) :=
  (t.branch p q).congr (by intro x; dsimp only; split <;> rfl)
theorem Tree.output [DecidableEq α] (p : Tree e c a) (u : ∀ x y, c x = c y → x = y) :
    W e (fun x => Writer.print (a x)) :=
  (W.map p Dict.run).congr (fun _ => render _ (fun x _ y _ => u x y))

theorem Tree.each (p : L e k l)
    (q : Tree (extend e k) c (fun z => f z.1 z.2)) :
    Tree e c (fun x => Select.each (l x) (f x)) := by
  let t := token [false,false,true,false]
  apply ((p.flat (f:=fun x y => t ++ stream (f x y) c) ((W.const _).append q)).append
    (W.const (stream top c))).congr
  intro x; dsimp only [Select.each]; generalize l x = v
  induction v with
  | nil => rfl
  | cons y v ih => simp only [List.flatMap_cons,List.map_cons,meet,stream_conj,List.append_assoc,ih,t]

theorem Tree.someF (p : L e k l)
    (q : Tree (extend e k) c (fun z => f z.1 z.2)) :
    Tree e c (fun x => Select.someF (l x) (f x)) := by
  let t := token [false,false,true,true]
  apply ((p.flat (f:=fun x y => t ++ stream (f x y) c) ((W.const _).append q)).append
    (W.const (stream bot c))).congr
  intro x; dsimp only [Select.someF]; generalize l x = v
  induction v with
  | nil => rfl
  | cons y v ih => simp only [List.flatMap_cons,List.map_cons,joinF,stream_disj,List.append_assoc,ih,t]

end IK.Emit
