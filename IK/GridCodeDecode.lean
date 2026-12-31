import IK.GridCodeCodec
import IK.Routing
/-! Compiled decoding and re-encoding for arbitrary input words. -/
namespace IK.GridCode
open Resource Resource.Stack.Code Dict Emit
open Resource.Stack (Word)
open Tile (Letter Square)

theorem readN_run (w : Word) (n) (s z : Word) :
    right (iter (tick (fun _ x => pair x []) w) (pair s z) n) =
      z ++ pack (readN n s) := by
  induction n generalizing s z with
  | zero => simp [iter,readN,pack]
  | succ n ih =>
    rw [iter,tick,left_pair,right_pair,readN]
    by_cases h : s = []
    · subst s; rw [if_pos rfl,if_pos rfl,frozen,right_pair,pack,List.append_nil]
    · rw [if_neg h,if_neg h,ih,List.append_assoc,pack]
      simp [pair,frame]

theorem words_poly : Poly (fun s => pack (words s)) := by
  apply (scan_poly (fun _ x => pair x []) (Realizes.identity.snd.pairOf (Realizes.const []))).congr
  intro s
  rw [scan,readN_run,List.nil_append]; rfl

theorem words_cost {g : Word → Word} (h : Poly g) : L id id (fun s => words (g s)) :=
  ⟨_,h.compose words_poly,by intro w; simp⟩

theorem letter_poly : Poly (fun s => Mid.letter id (toLetter s)) := by
  have a : Poly id := Realizes.identity
  have b := Dict.ifEq a.fst (Realizes.const [true]) (Realizes.const [true]) (Realizes.const [false])
  apply (b.pairOf a.snd).congr
  intro w
  simp only [toLetter,Mid.letter,Mid.productCode,Mid.sign,id]
  split <;> simp_all

theorem double_poly : Poly (fun s => Mid.duo id (toPair s)) :=
  (Realizes.identity.fst.compose letter_poly).pairOf (Realizes.identity.snd.compose letter_poly)

theorem letter_cost {g : Word → Word} (h : Poly g) :
    L id (Mid.letter id) (fun s => fromL (g s)) :=
  (words_cost h).map (f:=fun _ => toLetter) (argument.map letter_poly)
theorem double_cost {g : Word → Word} (h : Poly g) :
    L id (Mid.duo id) (fun s => fromD (g s)) :=
  (words_cost h).map (f:=fun _ => toPair) (argument.map double_poly)

attribute [local irreducible] left right rest

theorem decoded : Mid.Tables id id table := by
  have t := rest_poly.compose rest_poly
  have a := words_cost t.fst
  have b := double_cost t.snd.fst
  have c := double_cost t.snd.snd.fst
  have d := letter_cost t.snd.snd.snd.fst
  have e := letter_cost t.snd.snd.snd.snd
  refine ⟨fun _ _ h => h,?_,?_,?_,?_,?_⟩ <;> simp only [table,parse] <;> assumption

variable {γ X : Type} {e : X → Word} {c : γ → Word} {G : X → Square γ} {m d : X → Nat}

theorem board_cost (q : Mid.Tables e c G) :
    W e (fun x => board (rename c (G x))) := by
  apply (W.both q.tiles (W.both q.horizontal (W.both q.vertical
    (W.both q.initial q.final)))).congr
  intro x
  simp only [board,rename,listD,listL,List.map_map]
  rfl

theorem frame_cost {f : X → Word} (p : N e m) (q : W e f) :
    W e (fun x => frame (m x) (f x)) :=
  W.append p (q.cons false)

theorem encode_cost (u : N e m) (v : N e d) (q : Mid.Tables e c G) :
    W e (fun x => encode (m x) (d x) (rename c (G x))) :=
  frame_cost u (frame_cost v (board_cost q))

theorem base_cost : N id base := (W.map (W.input id) field_poly).length
theorem rank_cost : N id rank := (W.map (W.input id) (rest_poly.compose field_poly)).length

theorem same (S : Square Word) : rename id S = S := by
  have l : letter (id : Word → Word) = id := rfl
  have d : duo (id : Word → Word) = id := rfl
  simp [rename,l,d]
theorem reprint : W id (fun s => encode (base s) (rank s) (table s)) :=
  (encode_cost base_cost rank_cost decoded).congr (by intro x; rw [same])
end IK.GridCode
