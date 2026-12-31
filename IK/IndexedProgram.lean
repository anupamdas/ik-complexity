import IK.IndexedChecks
import IK.IndexedZeroTable
/-! Fixed instruction table over addresses, constructors and counters. -/
namespace IK.Indexed
open IndexedZero
inductive Tree where
  | nd (ids : List Nat) (cs : List Tree)
abbrev Trees := List Tree
abbrev Ids := List Nat
def Tree.ids : Tree → Ids | .nd l _ => l
def Tree.cs : Tree → Trees | .nd _ c => c
def tip (s : Trees) := s.headD (.nd [] [])
inductive Want
 | omit (x : Nat)
 | hit (r : Nat) (path : Trees) (x : Nat)
inductive Kont
 | finish
 | siblings (head : Tree) (rest : Kont)
 | descend (r j : Nat) (l : Ids) (rest : Kont)
structure Ticket where
  budget : Nat
  fuel : Nat
  want : Want
structure Env where
  budget : Nat
  fuel : Nat
  here : Trees
inductive Mode
 | require (e : Env)
 | seek (w : Want)
inductive Cmd
 | start
 | tower (d n : Nat)
 | pow (d n v : Nat)
 | double (d n v j : Nat)
 | square (n i j v : Nat)
 | enter (t : Ticket)
 | forest (t : Ticket) (c : Kont) (r b : Nat)
 | yield (t : Ticket) (c : Kont) (v : Trees)
 | label (t : Ticket) (c : Kont) (r b n : Nat) (l : Ids)
 | pick (t : Ticket) (c : Kont) (r b n : Nat) (l src : Ids)
 | divide (t : Ticket) (c : Kont) (r i j : Nat) (l : Ids)
 | walk (m : Mode) (r : Nat) (v anc : Trees)
 | here (m : Mode) (r : Nat) (p : Tree) (anc : Trees)
 | allRows (e : Env) (r : Nat) (s : Trees) (l : Ids)
 | relevant (e : Env) (r : Nat) (s : Trees) (x : Nat)
 | ask (e : Env) (r : Nat) (s : Trees) (x : Nat)
 | offer (e : Env) (w : Want)
 | matchAt (w : Want) (r : Nat) (s : Trees)
 | endAt (x : Nat) (p : Tree)
 | loc (x : Nat) (p : Tree)
 | parts (g : Gate) (l : Ids) (x y : Nat)
 | children (allB flag : Bool) (x : Nat) (l : Trees)
 | test (positive : Bool) (x : Nat) (l : Ids)
 | sub (l v : Ids)
 | compare (r : Nat) (p q : Tree)
 | each (r : Nat) (u v : Trees)
 | find (r : Nat) (p : Tree) (v : Trees)
 | up (r : Nat) (s t : Trees)

def depth (u : Input) := (fetch u u.root).depth
def Mode.gate : Mode → Gate | .require _ => .both | .seek _ => .either
def Mode.empty : Mode → Bool | .require _ => true | .seek _ => false
def nextWant (u : Input) (v : Trees) (w : Want) : Cmd :=
  match w with
  | .omit x => .children false false x v
  | .hit .. => .walk (.seek w) (depth u) v []

def prep (u : Input) : Cmd → Op Cmd
 | .start => .flip (.tower (depth u) (u.ms.size+3))
 | .tower 0 n => .go (.square n n 0 0)
 | .tower (d+1) n => .go (.pow d n 1)
 | .pow d 0 v => .go (.tower d v)
 | .pow d (n+1) v => .go (.double d n v v)
 | .double d n v 0 => .go (.pow d n v)
 | .double d n v (j+1) => .go (.double d n (v+1) j)
 | .square n i (j+1) v => .go (.square n i j (v+1))
 | .square n (i+1) 0 v => .go (.square n i n v)
 | .square n 0 0 v => .go (.enter ⟨v,n,.omit u.root⟩)
 | _ => .stop false

def build (u : Input) : Cmd → Op Cmd
 | .enter ⟨_,0,_⟩ => .stop false
 | .enter ⟨b,k+1,w⟩ => .go (.forest ⟨b,k,w⟩ .finish (depth u) b)
 | .forest t c _ 0 => .go (.yield t c [])
 | .forest t c r (b+1) => .fork .either (.yield t c []) (.label t c r b u.ms.size [])
 | .yield t .finish v =>
    .fork .both (nextWant u v t.want) (.walk (.require ⟨t.budget,t.fuel,v⟩) (depth u) v [])
 | .yield t (.siblings p c) v => .go (.yield t c (p::v))
 | .yield t (.descend r j l c) v => .go (.forest t (.siblings (.nd l v) c) (r+1) j)
 | .label t c r b 0 l => .go (.divide t c r 0 b l)
 | .label t c r b (n+1) l =>
    .fork .either (.divide t c r 0 b l) (.pick t c r b n l u.ids)
 | .pick _ _ _ _ _ _ [] => .stop false
 | .pick t c r b n l (x::s) =>
    .fork .either (.label t c r b n (x::l)) (.pick t c r b n l s)
 | .divide t c 0 _ j l => .go (.forest t (.siblings (.nd l []) c) 0 j)
 | .divide t c (r+1) i 0 l => .go (.forest t (.descend r 0 l c) r i)
 | .divide t c (r+1) i (j+1) l =>
    .fork .either (.forest t (.descend r (j+1) l c) r i) (.divide t c (r+1) (i+1) j l)
 | _ => .stop false

def scan (u : Input) : Cmd → Op Cmd
 | .walk m _ [] _ => .stop m.empty
 | .walk m r (p::v) a => .fork m.gate (.here m r p a) (.walk m r v a)
 | .here m r p a =>
   let s := p::a
   let c := match m with
     | .require e => Cmd.allRows e r s u.ids
     | .seek w => Cmd.matchAt w r s
   match r with
   | 0 => .go c
   | i+1 => .fork m.gate c (.walk m i p.cs s)
 | .allRows _ _ _ [] => .stop true
 | .allRows e r s (x::l) =>
   .fork .both (.relevant e r s x) (.allRows e r s l)
 | .relevant e r s x =>
   if (fetch u x).depth ≤ r then .fork .both (.loc x (tip s)) (.ask e r s x)
   else .stop true
 | .ask e r s x =>
   match (fetch u x).tag with
   | 4 | 5 => .fork .either (.test true x (tip s).ids) (.offer e (.hit r s x))
   | _ => .stop true
 | .offer e w => .fork .either (nextWant u e.here w) (.enter ⟨e.budget,e.fuel,w⟩)
 | .matchAt (.hit i t x) r s =>
   if i = r then .fork .both (.up r t s) (.endAt x (tip s)) else .stop false
 | _ => .stop false

def localStep (u : Input) : Cmd → Op Cmd
 | .endAt x p =>
   let f := fetch u x
   match f.tag with
   | 4 => .fork .both (.test true f.left p.ids) (.test false f.right p.ids)
   | 5 => .go (.children false false f.left p.cs)
   | _ => .stop false
 | .loc x p =>
   let f := fetch u x
   match f.tag with
   | 1 => .go (.test false x p.ids)
   | 2 => .fork .same (.test true x p.ids) (.parts .both p.ids f.left f.right)
   | 3 => .fork .same (.test true x p.ids) (.parts .either p.ids f.left f.right)
   | 4 => .fork .either (.test false x p.ids) (.parts .same p.ids f.left f.right)
   | 5 => .fork .either (.test false x p.ids) (.children true true f.left p.cs)
   | 6 => .fork .same (.test true x p.ids) (.children false true f.left p.cs)
   | _ => .stop true
 | .parts .same l x y => .fork .either (.test false x l) (.test true y l)
 | .parts g l x y => .fork g (.test true x l) (.test true y l)
 | .children a _ _ [] => .stop a
 | .children a b x (p::t) =>
   .fork (if a then .both else .either) (.test b x p.ids) (.children a b x t)
 | .test b _ [] => .stop (!b)
 | .test b x (y::l) => if y = x then .stop b else .go (.test b x l)
 | _ => .stop false

def maps : Cmd → Op Cmd
 | .sub [] _ => .stop true
 | .sub (x::l) v => .fork .both (.test true x v) (.sub l v)
 | .compare 0 p q => .go (.sub p.ids q.ids)
 | .compare (r+1) p q => .fork .both (.sub p.ids q.ids) (.each r p.cs q.cs)
 | .each _ [] _ => .stop true
 | .each r (p::l) v => .fork .both (.find r p v) (.each r l v)
 | .find _ _ [] => .stop false
 | .find r p (q::l) => .fork .either (.compare r p q) (.find r p l)
 | .up _ [] [] => .stop true
 | .up r (p::s) (q::t) => .fork .both (.compare r p q) (.up (r+1) s t)
 | _ => .stop false

def step (u : Input) (c : Cmd) : Op Cmd :=
 match c with
 | .start | .tower .. | .pow .. | .double .. | .square .. => prep u c
 | .enter .. | .forest .. | .yield .. | .label .. | .pick .. | .divide .. => build u c
 | .walk .. | .here .. | .allRows .. | .relevant .. | .ask .. | .offer .. | .matchAt .. => scan u c
 | .loc .. | .parts .. | .children .. | .test .. | .endAt .. => localStep u c
 | _ => maps c
end IK.Indexed
