import IK.PrintTree
/-! Raw task trees have tile identifiers at the value leaves.
Resolution performs a linear search exactly at those leaves.
The play rules and all four forbidden families are expanded before
the ranks are attached. -/
namespace IK.Print
open F Rank Rank.Board Tile Resource
variable {γ : Type}
abbrev Raw (γ : Type) := D ⊕ Letter γ
abbrev Draft (γ : Type) := Tag × Tag × F (Raw γ)

def draft (B : Square γ) (d : Nat) : Play (Raw γ) Place γ where
  start := atom (.inl (.inl (.mark .start)))
  active := atom (.inl (.inl (.mark .active)))
  spent := atom (.inl (.inl (.mark .spent)))
  done := atom (.inl (.inl (.mark .done)))
  tiles := B.tiles
  commit p u a :=
    impl (conj (atom (.inl (.inl (.pub (.slot (d+1)))))) (conj
      (atom (.inl (.inr (false,p.1)))) (atom (.inl (.inr (true,p.2))))))
      (disj (atom (.inl (.inl (.pub (.dead (d+1)))))) (atom (.inr (u,a))))

def basicDraft (B : Square γ) (d : Nat) : List (Draft γ) :=
 [(.first,.first,(draft B d).beginAt here),
  (.any,.any,excl (draft B d) here),
  (.step,.any,two (draft B d) here [east]),
  (.last,.step,two (draft B d) here [wrap]),
  (.last,.last,two (draft B d) here [])]
def banDraft (B : Square γ) (d : Nat) (u v : Tag) (r : Place)
    (p : Letter γ × Letter γ) : Draft γ :=
  (u,v,pairBan (draft B d) here r p.1 p.2)
def plan (B : Square γ) (d : Nat) (t : Missing γ) :=
  basicDraft B d ++ t.hor.map (banDraft B d .step .any east) ++
    t.ver.map (banDraft B d .any .step north) ++
    t.ini.map (fun p => banDraft B d .first .first here (p.1,p.1)) ++
    t.fin.map (fun p => banDraft B d .last .last here (p.1,p.1))

variable [DecidableEq γ] (B : Square γ)
def identify : Raw γ → D
 | .inl p => p
 | .inr (u,a) => .inl (val B u a)
def resolve : Raw γ → Run (F D)
 | .inl p => ⟨atom p,8⟩
 | .inr (u,a) =>
    let t := lookup a B.tiles
    ⟨atom (.inl (.old (.pub (.bit t.out.2 u)))),t.steps+8⟩
theorem resolve_ok (p : Raw γ) :
    (resolve B p).out = atom (identify B p) ∧ (resolve B p).steps ≤ 12*B.tiles.length+10 := by
  rcases p with p|⟨u,x⟩
  · simp [resolve,identify]
  · have t := lookup_ok x B.tiles; simp [resolve,identify,val,t.1]; omega

def lowerDraft (j : Draft γ) : Task := (j.1,j.2.1,j.2.2.rename (identify B))

theorem mapMeet {α β ι : Type} (f : α → β) (l : List ι) (g : ι → F α) :
    (Select.each l g).rename f = Select.each l (fun x => (g x).rename f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [Select.each,List.map_cons,meet,rename] at *; rw [ih]

theorem mapJoin {α β ι : Type} (f : α → β) (l : List ι) (g : ι → F α) :
    (joinF (l.map g)).rename f = joinF (l.map (fun x => (g x).rename f)) := by
  induction l <;> simp [joinF,rename, *]

theorem mapped (d : Nat) (p : Place) (u : Bool) :
    ((draft B d).respond p u).rename (identify B) = (printed B d).respond p u := by
  rw [Play.respond,mapJoin]; rfl

theorem basic_ok (d : Nat) :
    (basicDraft B d).map (lowerDraft B) = basics B d := by
  simp only [basicDraft,basics,List.map_cons,List.map_nil,lowerDraft,two,Play.step,
    Play.goal,Play.beginAt,Play.filled,excl,mapMeet,Play.forbid,rename,mapped]
  rfl

theorem plan_ok (d : Nat) : (plan B d (forbidden B)).map (lowerDraft B) = jobs B d := by
  simp only [plan,List.map_append,basic_ok,List.map_map]; rfl

/-- 64 per template node and list cell for constructing the draft,
including nested response, two-move and exclusion loops. Resolving
identifiers is a second traversal with separate search charges. -/
def tasks : List (Draft γ) → Run Tasks
 | [] => ⟨[],8⟩
 | j::l =>
    let a := expand (resolve B) j.2.2
    let r := tasks l
    ⟨(j.1,j.2.1,a.out)::r.out,64*(j.2.2.len+1)+a.steps+r.steps⟩

theorem tasks_ok (l : List (Draft γ)) : (tasks B l).out = l.map (lowerDraft B) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [tasks,ih,List.map_cons,lowerDraft,
      renamed (resolve B) (identify B) (fun x => (resolve_ok B x).1)]

theorem tasks_work (l : List (Draft γ)) :
    (tasks B l).steps ≤ 8+(64+(16+(12*B.tiles.length+10)))*mass (l.map (lowerDraft B)) := by
  induction l with
  | nil => simp [tasks,mass]
  | cons j l ih =>
    have u := expansion (resolve B) (fun x => (resolve_ok B x).2) j.2.2
    simp only [tasks,List.map_cons,mass,lowerDraft,Select.re_len,Nat.mul_add,Nat.mul_one]
    rw [Nat.add_mul 64 _ j.2.2.len]
    omega

def topTasks (d : Nat) (t : Missing γ) := tasks B (plan B d t)
def taskCost (n : Nat) := 8+(64+(16+(12*n+10)))*cap n
theorem tasks_bound (d : Nat) {n} (e : B.tiles.length ≤ n) :
    (topTasks B d (forbidden B)).out = jobs B d ∧
    (topTasks B d (forbidden B)).steps ≤ taskCost n := by
  refine ⟨(tasks_ok ..).trans (plan_ok ..),?_⟩
  apply Nat.le_trans (tasks_work ..)
  rw [plan_ok]; unfold taskCost
  have t := mass_cost B d
  apply Nat.add_le_add (Nat.le_refl _)
  apply Nat.mul_le_mul (by omega)
  apply Nat.le_trans t
  unfold cap
  with_reducible repeat' first | exact Nat.le_refl _ | exact e | apply Nat.add_le_add | apply Nat.mul_le_mul
end IK.Print
