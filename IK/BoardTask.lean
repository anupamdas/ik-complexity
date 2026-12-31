import IK.Board
namespace IK.Rank.Board
open Tile F Select IPC Carry
variable {γ : Type} [DecidableEq γ] {M : Model A} {m d n i j : Nat} {x : M.W}
def here : Place := (false,false)
def east : Place := (true,false)
def north : Place := (false,true)
def wrap : Place := (true,true)

variable (B : Square γ)
def basics (d : Nat) : Tasks :=
 [(.first,.first,(printed B d).beginAt here),
  (.any,.any,excl (printed B d) here),
  (.step,.any,two (printed B d) here [east]),
  (.last,.step,two (printed B d) here [wrap]),
  (.last,.last,two (printed B d) here [])]
def forbid (d : Nat) (u v : Tag) (r : Place) (p : Letter γ × Letter γ) : Task :=
  (u,v,pairBan (printed B d) here r p.1 p.2)
def endpoint (d : Nat) (t : Tag) (p : Letter γ × Letter γ) : Task :=
  forbid B d t t here (p.1,p.1)
def illegal (f : Letter γ × Letter γ → Prop) [DecidablePred f] :=
  B.pairs.filter (fun p => decide (¬f p))
def jobs (d : Nat) : Tasks :=
  basics B d ++
    (illegal B (fun p => p ∈ B.horizontal)).map (forbid B d .step .any east) ++
    (illegal B (fun p => p ∈ B.vertical)).map (forbid B d .any .step north) ++
    (illegal B (fun p => p.1 ∈ B.initial)).map (endpoint B d .first) ++
    (illegal B (fun p => p.1 ∈ B.final)).map (endpoint B d .last)

theorem legal (d) : Safe (jobs B d) := by
  have a (k : Place) (u : Bool) (t : γ) : Cost ((printed B d).commit k u t) 9 :=
    ⟨rfl,Nat.le_refl _⟩
  have b (k u) : ((printed B d).respond k u).md = 0 :=
    (Cost.anyOf B.tiles (fun t _ => a k u t)).1
  have c (k) : ((printed B d).filled k).md = 0 := by simp [Play.filled,md,b]
  have z (l : List Place) : (two (printed B d) here l).md = 0 := by
    have r (u) : ((printed B d).goal here u l).md = 0 := by
      cases l <;> simp only [Play.goal,md,c,b] <;> rfl
    simp only [two,Play.step,md,r,c]; rfl
  have p (k u v) : (pairBan (printed B d) here k u v).md = 0 := by
    rw [pairBan,md,md,md,(a ..).1,(a ..).1]; rfl
  intro t h
  simp only [jobs,basics,List.mem_append,List.mem_map,List.mem_cons,List.mem_nil_iff] at h
  rcases h with ((((rfl|rfl|rfl|rfl|rfl|f)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩
  · simp only [Play.beginAt,md,c]; rfl
  · apply each_pure; intro u _; apply each_pure; intro v _
    rw [Play.forbid,md,md,md,(a ..).1,(a ..).1]; rfl
  · exact z _
  · exact z _
  · exact z _
  · contradiction
  all_goals exact p _ _ _

theorem right_step (a : i+1 < size n) (j) :
    position n i j east = pack n i j + 1 := by
  change pack n ((i+1)%size n) j = _
  rw [Nat.mod_eq_of_lt a,pack,pack,Nat.add_assoc]

theorem next_row (a : i = size n-1) (b : j+1 < size n) :
    position n i j wrap = pack n i j + 1 := by
  have := pos n
  change pack n ((i+1)%size n) ((j+1)%size n) = _
  rw [show i+1 = size n by omega,Nat.mod_self,Nat.mod_eq_of_lt b,pack,pack,Nat.mul_succ]
  omega

theorem above (a : j+1 < size n) (i) :
    position n i j north = pack n i (j+1) := by
  change pack n i ((j+1)%size n) = _
  rw [Nat.mod_eq_of_lt a]
end IK.Rank.Board
