import IK.EmitLayers
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
variable {X : Type} {e : X → Word} {d : X → Nat}

theorem initI (h : N e d) : Tree e label (fun x => I (d x)) := Tree.atom (slot h)
theorem initZ (h : N e d) : Tree e label (fun x => Z (d x)) := Tree.atom (dead h)
theorem initP (h : N e d) (v) : Tree e label (fun x => P (d x) v) := Tree.atom (pay h v)
theorem read (h : N e d) (b : Flag Bool) :
    Tree e col (fun x => (raw (d x) b).rename Sum.inl) := by
  apply entering
  cases b
  · exact Tree.const _
  · exact Tree.const _
  · exact Tree.const _
  · exact Tree.const _
  · exact initI h
  · exact Tree.const _
  · exact (initZ h).either (Tree.const _)

theorem write_job {f : X → F T} (t : Tag) (a : Tree e col f) :
    W e (fun x => job (t,f x)) := (W.const (tag t)).both a

macro "play_program" : tactic =>
  `(tactic|
    (simp only [Play.beginAt,excl,two,Play.step,Play.goal,Play.forbid,pairBan,Play.filled,
      Play.respond,gameForm,play,joinF,List.map_cons,List.map_nil,Select.each,meet]
     with_reducible repeat' first
       | exact Tree.const _ | apply read | assumption
       | apply Tree.both | apply Tree.either | apply Tree.arr))

theorem rules (h : N e d) : L e job (fun x => law (d x)) := by
  unfold law
  apply L.append
  · apply L.append
    · apply L.one
      · apply write_job; play_program
      apply L.one
      · apply write_job; play_program
      apply L.one
      · apply write_job; play_program
      apply L.single
      apply write_job; play_program
    · apply L.fix
      intro b; unfold ban; apply write_job; play_program
  · apply L.fix
    intro b; unfold ban; apply write_job; play_program

theorem inner_cost (h : N e d) : L e job (fun x => inner (d x)) := by
  unfold inner
  apply L.one _ (rules h)
  unfold uniform
  apply write_job
  simp only [Samples.onLive,Samples.allOf]
  have v := h.add (N.const 1)
  with_reducible repeat' first
    | exact Tree.const _ | apply Tree.both | apply Tree.either | apply Tree.arr
    | apply entering | apply initI | apply initZ | apply initP | assumption

end IK.Emit
