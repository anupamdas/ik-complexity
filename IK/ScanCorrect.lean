import IK.ScanGrammar
/-! Correctness in both directions. The extraction argument cuts an
accepting input exactly where the pending operand has been consumed. -/
namespace IK.Resource.Scan
open F Input Stack

theorem read_one (a : F Nat) (d : Nat) (l : Pending) (w : Word) (e : a.md ≤ d) :
    run (bits a ++ w) (start (d::l)) = run w (start l) := by
  induction a generalizing d l w with
  | atom n => exact digits_run n w l true (fun _ => rfl)
  | bot => rfl
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md,Nat.max_le] at e
    simp only [bits,List.cons_append,List.append_assoc]
    exact (i d (d::l) (bits b ++ w) e.1).trans (j d l w e.2)
  | box a h | dia a h =>
    simp only [md] at e
    cases d with
    | zero => omega
    | succ d => exact h d l w (Nat.le_of_succ_le_succ e)

def Extract (w : Word) (d : Nat) (l : Pending) :=
  ∃ (a : F Nat) (v : Word), w = bits a ++ v ∧ a.md ≤ d ∧ run v (start l) = done

theorem peel (w : Word) (d : Nat) (l : Pending)
    (h : run w (start (d::l)) = done) : Extract w d l := by
  induction w using (measure List.length).wf.induction generalizing d l with
  | h w ih =>
    match w with
    | [] | [_] | [_,_] => simp [start,atMode,step,done] at h
    | a::b::c::w =>
      have short : (measure List.length).rel w (a::b::c::w) := by
        change w.length < _; simp; omega
      have pair (t : run w (start (d::d::l)) = done) :
          ∃ (x y : F Nat) (v : Word), w = bits x ++ bits y ++ v ∧
            max x.md y.md ≤ d ∧ run v (start l) = done := by
        obtain ⟨x,u,e,m,t'⟩ := ih w short d (d::l) t
        have less : (measure List.length).rel u (a::b::c::w) := by
          change u.length < _
          simp only [e,List.length_cons,List.length_append]; omega
        obtain ⟨y,v,f,n,z⟩ := ih u less d l t'
        exact ⟨x,y,v,by rw [e,f,List.append_assoc],Nat.max_le.mpr ⟨m,n⟩,z⟩
      have modal (t : run w (descend (d::l)) = done) :
          ∃ (x : F Nat) (v : Word), w = bits x ++ v ∧ x.md + 1 ≤ d ∧ run v (start l) = done := by
        cases d with
        | zero => simp [descend,done,start,atMode] at t
        | succ d =>
          obtain ⟨x,u,e,m,t'⟩ := ih w short d l t
          exact ⟨x,u,e,Nat.succ_le_succ m,t'⟩
      cases a <;> cases b <;> cases c
      · obtain ⟨n,u,f,_,t⟩ := digits_extract w l true h
        exact ⟨.atom n,u,by rw [f]; rfl,Nat.zero_le _,t⟩
      · exact ⟨.bot,w,rfl,Nat.zero_le _,h⟩
      · obtain ⟨x,y,v,e,g,r⟩ := pair h
        exact ⟨.conj x y,v,by rw [e]; rfl,g,r⟩
      · obtain ⟨x,y,v,e,g,r⟩ := pair h
        exact ⟨.disj x y,v,by rw [e]; rfl,g,r⟩
      · obtain ⟨x,y,v,e,g,r⟩ := pair h
        exact ⟨.impl x y,v,by rw [e]; rfl,g,r⟩
      · obtain ⟨x,v,e,g,r⟩ := modal h
        exact ⟨.box x,v,by rw [e]; rfl,g,r⟩
      · obtain ⟨x,v,e,g,r⟩ := modal h
        exact ⟨.dia x,v,by rw [e]; rfl,g,r⟩
      · change run w none = done at h
        rw [reject] at h; contradiction

theorem finished {w} (h : run w done = done) : w = [] := by
  match w with
  | [] => rfl
  | [_] | [_,_] => simp [done,start,atMode,step] at h
  | a::b::c::w =>
    change run w (applyTag a b c []) = done at h
    rw [applyTag,reject] at h; contradiction

theorem correct (d w) : accepts d w ↔ ∃ a : F Nat, canonical w = some a ∧ a.md ≤ d := by
  constructor
  · intro h
    obtain ⟨a,u,e,m,t⟩ := peel w d [] h
    rw [finished t,List.append_nil] at e
    exact ⟨a,(canonical_iff ..).mpr e.symm,m⟩
  · rintro ⟨a,h,m⟩
    obtain rfl := (canonical_iff ..).mp h
    simpa [accepts] using read_one a d [] [] m
end IK.Resource.Scan
