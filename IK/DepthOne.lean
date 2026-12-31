import IK.TemplateSize
import IK.Shallow
/-! An unconditional depth-one reduction and the sharp countermodel
lower bound. No interpolation or game-preparation premises are used. -/
namespace IK.Tile
open F Select
variable {γ : Type} {m : Nat} {G : Game γ}

theorem finite_cap (G : Game γ) : ∃ k, Capped G k := by
  suffices ∀ l : List (Ban γ), ∃ k, ∀ t ∈ l, t.1.units ≤ k from this G.bans
  intro l
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max a.1.units n,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h b e) (Nat.le_max_right _ _)

theorem pure_template (G : Game γ) (m) : (template G m).md = 0 := by
  obtain ⟨_,u⟩ := finite_cap G
  exact (template_size m u).1

theorem height (G : Game γ) (m) : (formula G m).md = 1 :=
  (compiled Flag.start (pure_template G m)).1

theorem correct (G : Game γ) (h : 0 < m) :
    (¬Valid .k (formula G m)) ↔ win G m := by
  rw [formula,equivalence (pure_template G m)]
  constructor
  · rintro ⟨M,x,f,t⟩
    exact (winning ((instantiated h).mp t) f).1
  · intro v
    exact ⟨tree G m,none,id,(instantiated h).mpr (from_strategy v)⟩

theorem countermodel (h : 0 < m) (M : Model (Var (Flag γ))) (x : M.W)
    (f : ¬ M.sat (formula G m) x) :
    win G m ∧ ∃ l : List M.W, l.length = 2^(2^m) ∧ l.Pairwise (Play.Inc M) ∧
      ∀ y ∈ l, M.le x y := by
  obtain ⟨z,e,k,v⟩ := expand (pure_template G m) f
  obtain ⟨q,l,a,b,c⟩ := winning ((instantiated h).mp v) k
  exact ⟨q,l,a,b,fun y j => M.trans e (c y j)⟩

theorem k4_correct (G : Game γ) (h : 0 < m) :
    (¬Valid .k4 (formula G m)) ↔ win G m := by
  rw [shallow_k4 _ (Nat.le_of_eq (height _ _)),correct G h]

def guardedGame (G : Game γ) (m) := guard 0 (formula G m)

theorem guarded_correct (G : Game γ) (h : 0 < m) (L : Logic) :
    (¬Valid L (guardedGame G m)) ↔ win G m := by
  rw [guardedGame,← level_guards,correct G h]

theorem guarded_antichain (h : 0 < m) (M : Model (Alphabet (Var (Flag γ)))) (x : M.W)
    (f : ¬ M.sat (guardedGame G m) x) :
    ∃ l : List M.W, l.length = 2^(2^m) ∧ l.Pairwise (Play.Inc M) := by
  have t := mt (filtered_truth M (formula G m) 0 x).mp f
  obtain ⟨_,l,a,b,c⟩ := countermodel h (filtered M) (0,x) t
  refine ⟨l.map Prod.snd,by rwa [List.length_map],List.pairwise_map.mpr ?_⟩
  apply List.Pairwise.imp_of_mem _ b
  intro p q u v g
  have eq := (c p u).1.symm.trans (c q v).1
  exact ⟨fun t => g.1 ⟨eq,t⟩,fun t => g.2 ⟨eq.symm,t⟩⟩

def free : Game Unit := ⟨[()],[]⟩

theorem trivial_win (m : Nat) : win free m := by
  unfold win
  generalize List.range (size m) = l
  suffices ∀ a, (board free m).Wins (payoff free) l a from this []
  induction l with
  | nil =>
    intro a r _ s _ t v
    exact False.elim (List.not_mem_nil v)
  | cons _ l ih => exact fun _ _ => ⟨(),List.mem_cons_self,ih _⟩

theorem linear (m : Nat) :
    (formula free m).md = 1 ∧ (formula free m).len ≤ 4936*m+5464 := by
  obtain ⟨a,t⟩ := depth_size m (G:=free) (k:=0) (by simp [Capped,free])
  refine ⟨a,?_⟩
  simp only [templateCost,answerCost,cellCost,free,List.length_cons,List.length_nil,
    Nat.zero_mul,Nat.one_mul] at t ⊢
  omega

/-- Theorem 1.2 for d = 1. The letter type does not depend on m. -/
theorem sharp_one (m : Nat) (h : 0 < m) :
    ∃ a : F (Var (Flag Unit)), a.md = 1 ∧ a.len ≤ 4936*m+5464 ∧ ¬ Valid .k a ∧
      ∀ (M : Model (Var (Flag Unit))) x, ¬M.sat a x →
        ∃ l : List M.W, l.length = 2^(2^m) ∧ l.Pairwise (Play.Inc M) :=
  ⟨formula free m,(linear m).1,(linear m).2,(correct free h).mpr (trivial_win _),
    fun M x f => by
      obtain ⟨_,l,a,b,_⟩ := countermodel h M x f
      exact ⟨l,a,b⟩⟩

theorem sharp_transfer (m : Nat) (h : 0 < m) :
    ∃ a : F (Alphabet (Var (Flag Unit))), a.md = 1 ∧ a.len ≤ 14808*m+16392 ∧
      (∀ L, ¬Valid L a) ∧
      ∀ (M : Model (Alphabet (Var (Flag Unit)))) x, ¬M.sat a x →
        ∃ l : List M.W, l.length = 2^(2^m) ∧ l.Pairwise (Play.Inc M) := by
  refine ⟨guardedGame free m,?_,?_,fun L => (guarded_correct free h L).mpr (trivial_win _),
    fun M x => guarded_antichain h M x⟩
  · rw [guardedGame,guard_md,height]
  · have := (linear m).2
    exact Nat.le_trans (guard_len 0 (formula free m)) (by omega)
end IK.Tile
