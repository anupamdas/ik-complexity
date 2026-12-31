import IK.Harvest
/-! Abstract the unspent part of a prefix model. The same verification
works for the two different kinds of sample cone used below. -/
namespace IK.Tile
open F Select
variable {γ : Type} {G : Game γ} {m i : Nat} {M : Model (Flag γ)} {x : M.W}

structure Stage (G : Game γ) (m : Nat) (M : Model (Flag γ)) (x : M.W) where
  atP : Pre G m → M.W
  above : ∀ p, M.le x (atP p)
  mono : ∀ p q, p.le q → M.le (atP p) (atP q)
  idle : ¬ M.V .active x
  running : ∀ p, M.V .active (atP p)
  live : ∀ p, ¬M.V .spent (atP p)
  ended : ∀ p, M.V .done (atP p) ↔ p.k = size m
  fresh : ∀ y, M.le x y → ¬M.V .start y → y = x
  genuine : ∀ y, M.le x y → ¬M.V .spent y → M.V .active y ∨ M.V .done y →
    ∃ p, y = atP p
  record : ∀ p i, i < size m → ∀ u a,
    M.sat ((board G m).commit i u a) (atP p) ↔ (i,u,a) ∈ p.h

namespace Stage
variable (s : Stage G m M x)
theorem response (p) (a : i < size m) (u : Bool) :
    M.sat ((board G m).respond i u) (s.atP p) ↔
      ∃ t ∈ G.tiles, (i,u,t) ∈ p.h := by
  change M.sat (someF G.tiles ((board G m).commit i u)) (s.atP p) ↔ _
  rw [some_sat]
  exact exists_congr fun t => and_congr Iff.rfl (s.record p i a u t)

theorem filled (p) (a : i < size m) :
    M.sat ((board G m).filled i) (s.atP p) ↔ i < p.k := by
  rw [Play.filled,Model.sat,s.response p a,s.response p a]
  constructor
  · rintro (⟨t,_,e⟩|⟨t,_,e⟩) <;> exact p.past _ e
  · intro h
    obtain ⟨⟨u,t⟩,k,v⟩ := p.total i h
    cases u
    · exact Or.inl ⟨_,k,v⟩
    · exact Or.inr ⟨_,k,v⟩

include s
theorem steps (a : i < size m) (l : List Nat)
    (shape : (i+1 = size m ∧ l = []) ∨ (i+1 < size m ∧ l = [i+1])) :
    M.sat (two (board G m) i l) x := by
  have move (u) : M.sat ((board G m).step i u l) x := by
    intro y e b z j g
    by_cases v : M.V .spent z
    · exact .inl v
    obtain ⟨p,rfl⟩ := s.genuine z (M.trans e j) v (.inl (M.mono j b))
    apply Or.inr
    apply (s.filled p a).mpr
    apply Classical.byContradiction
    intro no
    obtain ⟨q,f,d,t,k,r⟩ := p.request (Nat.le_of_not_gt no) a u
    have act := (s.response q a u).mpr ⟨t,k,r⟩
    rcases shape with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact s.live q (g _ (s.mono p q f) ⟨act,(s.ended q).mpr (d.trans w)⟩)
    · have h := (g _ (s.mono p q f) act).resolve_left (s.live q)
      have := (s.filled q w).mp h
      omega
  exact ⟨move false,move true⟩

theorem duties (h : win G m) : Duties G m M x := by
  have t := pos m
  refine ⟨?_,?_,fun _ a => s.steps (by omega) _ (.inr ⟨a,rfl⟩),
    s.steps (by omega) _ (.inl ⟨by omega,rfl⟩),?_⟩
  · intro y l g
    apply Classical.byContradiction
    intro b
    obtain rfl := s.fresh y l b
    let p := Pre.empty h
    have v := (g _ (s.above p) (s.running p)).resolve_left (s.live p)
    exact Nat.not_lt_zero _ ((s.filled p t).mp v)
  · intro i a
    refine each_sat.mpr fun u _ => each_sat.mpr fun v _ => ?_
    intro y l b
    apply Classical.byContradiction
    intro f
    obtain ⟨p,rfl⟩ := s.genuine y l f (.inl b.1)
    have g := p.single i _ _ ((s.record p i a false u).mp b.2.1)
      ((s.record p i a true v).mp b.2.2)
    exact Bool.false_ne_true (Prod.mk.inj g).1
  · intro i a j b z c d y l r
    apply Classical.byContradiction
    intro f
    obtain ⟨p,rfl⟩ := s.genuine y l f (.inr r.1)
    exact p.over ((s.ended p).mp r.1) (i,z.2.1) ((s.record p i a _ _).mp r.2.1)
      (j,z.2.2) ((s.record p j b _ _).mp r.2.2) z c d rfl rfl
end Stage
end IK.Tile
