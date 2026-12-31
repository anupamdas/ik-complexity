import IK.Selectors
/-! Single-move rules and extraction after preparation (§§5–6).
Universal bits are part of the committed letter. The final payoff sees a
history in reverse order. No hypothesis that a winning strategy exists. -/
namespace IK
open F
variable {α ι γ : Type} {M : Model α}

def joinF : List (F α) → F α
 | [] => bot
 | a::l => disj a (joinF l)
theorem join_sat (M : Model α) (l : List (F α)) (x : M.W) :
    M.sat (joinF l) x ↔ ∃ a ∈ l, M.sat a x := by
  induction l with
  | nil => simp [joinF,Model.sat]
  | cons a l ih => simp [joinF,Model.sat,ih]

structure Play (α ι γ : Type) where
  start : F α
  active : F α
  spent : F α
  done : F α
  tiles : List γ
  commit : ι → Bool → γ → F α

namespace Play
variable (G : Play α ι γ)

abbrev Hist (ι γ : Type) := List (ι × Bool × γ)
def respond (e : ι) (u : Bool) := joinF (G.tiles.map (G.commit e u))
def filled (e : ι) := disj (G.respond e false) (G.respond e true)
def beginAt (e : ι) := impl (impl G.active (disj G.spent (G.filled e))) G.start
def goal (e : ι) (u : Bool) : List ι → F α
 | [] => impl (conj (G.respond e u) G.done) G.spent
 | f::_ => impl (G.respond e u) (disj G.spent (G.filled f))
def step (e : ι) (u : Bool) (l : List ι) :=
  impl G.active (impl (G.goal e u l) (disj G.spent (G.filled e)))
def forbid (e : ι) (u v : Bool) (a b : γ) :=
  impl (conj G.active (conj (G.commit e u a) (G.commit e v b))) G.spent

def Schedule (M : Model α) (w : M.W) : List ι → Prop
 | [] => True
 | e::l => (∀ u, M.sat (G.step e u l) w) ∧
   (∀ a ∈ G.tiles, ∀ b ∈ G.tiles, M.sat (G.forbid e false true a b) w) ∧ Schedule M w l

def Current (M : Model α) (x : M.W) (l : List ι) :=
  M.sat G.active x ∧ ¬M.sat G.spent x ∧
    match l with
    | [] => M.sat G.done x
    | e::_ => ¬ M.sat (G.filled e) x

def Records (M : Model α) (x : M.W) (h : Hist ι γ) :=
  ∀ t ∈ h, M.sat (G.commit t.1 t.2.1 t.2.2) x

def Wins (pay : Hist ι γ → Prop) : List ι → Hist ι γ → Prop
 | [],h => pay h
 | e::l,h => ∀ u, ∃ a ∈ G.tiles, Wins pay l ((e,u,a)::h)

theorem one_move {w x : M.W} {e : ι} {l : List ι}
    (j : M.le w x) (q : G.Current M x (e::l)) (u : Bool)
    (s : M.sat (G.step e u l) w) :
    ∃ y, M.le x y ∧ G.Current M y l ∧ ∃ a ∈ G.tiles, M.sat (G.commit e u a) y := by
  have n : ¬ M.sat (G.goal e u l) x := by
    intro g
    exact q.2.2 (Or.resolve_left (s x j q.1 x (M.refl x) g) q.2.1)
  have pick : ∀ y, M.sat (G.respond e u) y →
      ∃ a ∈ G.tiles, M.sat (G.commit e u a) y := by
    intro y h
    obtain ⟨b,t,r⟩ := (join_sat M _ y).mp h
    obtain ⟨a,p,rfl⟩ := List.mem_map.mp t
    exact ⟨a,p,r⟩
  cases l with
  | nil =>
    rw [goal] at n
    obtain ⟨y,r,p,f⟩ := fail_imp n
    exact ⟨y,r,⟨M.persist _ r q.1,f,p.2⟩,pick y p.1⟩
  | cons b l =>
    rw [goal] at n
    obtain ⟨y,r,p,f⟩ := fail_imp n
    exact ⟨y,r,⟨M.persist _ r q.1,fun t => f (.inl t),fun t => f (.inr t)⟩,pick y p⟩

def Inc (M : Model α) (x y : M.W) := ¬ M.le x y ∧ ¬ M.le y x

/-- An explicit list of pairwise incomparable completions and the
alternating strategy are obtained in the same induction. -/
theorem extract {w x : M.W} (pay : Hist ι γ → Prop)
    (validEnd : ∀ y, M.le w y → G.Current M y [] → ∀ h, G.Records M y h → pay h)
    (l : List ι) (h : Hist ι γ) (s : G.Schedule M w l) (j : M.le w x)
    (q : G.Current M x l) (p : G.Records M x h) :
    G.Wins pay l h ∧ ∃ ys : List M.W, ys.length = 2^l.length ∧ ys.Pairwise (Inc M) ∧
      ∀ y ∈ ys, M.le x y ∧ G.Current M y [] := by
  induction l generalizing x h with
  | nil =>
    refine ⟨validEnd x j q h p,[x],rfl,by simp,?_⟩
    intro y m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨M.refl _,q⟩
  | cons e l ih =>
    rw [Schedule] at s
    have branch (u : Bool) :
        ∃ a ∈ G.tiles, G.Wins pay l ((e,u,a)::h) ∧
        ∃ ys : List M.W, ys.length = 2^l.length ∧ ys.Pairwise (Inc M) ∧
        ∀ y ∈ ys, M.le x y ∧ G.Current M y [] ∧ M.sat (G.commit e u a) y := by
      obtain ⟨v,r,t,a,m,k⟩ := G.one_move j q u (s.1 u)
      have recd : G.Records M v ((e,u,a)::h) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact k
        · exact M.persist _ r (p z hz)
      obtain ⟨win,ys,c,d,g⟩ := ih _ s.2.2 (M.trans j r) t recd
      exact ⟨a,m,win,ys,c,d,fun y hy =>
        ⟨M.trans r (g y hy).1,(g y hy).2,M.persist _ (g y hy).1 k⟩⟩
    constructor
    · intro u
      obtain ⟨a,m,k,_⟩ := branch u
      exact ⟨a,m,k⟩
    · obtain ⟨a,ma,_,ys,c,d,g⟩ := branch false
      obtain ⟨b,mb,_,zs,f,i,r⟩ := branch true
      refine ⟨ys++zs,by simp [c,f,Nat.pow_succ,Nat.mul_two],?_,?_⟩
      · apply List.pairwise_append.mpr
        refine ⟨d,i,?_⟩
        intro y hy z hz
        obtain ⟨xy,py,ky⟩ := g y hy
        obtain ⟨xz,pz,kz⟩ := r z hz
        have no := s.2.1 a ma b mb
        exact ⟨fun l => pz.2.1 (no z (M.trans j xz) ⟨pz.1,M.persist _ l ky,kz⟩),
               fun l => py.2.1 (no y (M.trans j xy) ⟨py.1,ky,M.persist _ l kz⟩)⟩
      · intro y m
        rcases List.mem_append.mp m with u|u
        · exact ⟨(g y u).1,(g y u).2.1⟩
        · exact ⟨(r y u).1,(r y u).2.1⟩

theorem prepared {w : M.W} (pay : Hist ι γ → Prop) (e : ι) (l : List ι)
    (start : M.sat (G.beginAt e) w) (ns : ¬M.sat G.start w)
    (s : G.Schedule M w (e::l))
    (validEnd : ∀ y, M.le w y → G.Current M y [] → ∀ h, G.Records M y h → pay h) :
    G.Wins pay (e::l) [] ∧
      ∃ ys : List M.W, ys.length = 2^(l.length+1) ∧ ys.Pairwise (Inc M) := by
  have t : ¬M.sat (impl G.active (disj G.spent (G.filled e))) w :=
    fun h => ns (start w (M.refl _) h)
  obtain ⟨x,j,p,q⟩ := fail_imp t
  obtain ⟨win,ys,len,inc,_⟩ := G.extract pay validEnd (e::l) [] s j
    ⟨p,fun f => q (.inl f),fun f => q (.inr f)⟩ (by intro a ha; simp at ha)
  exact ⟨win,ys,len,inc⟩
end Play
end IK
