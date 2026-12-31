import IK.OneName
import IK.Storage
/-! Box records consist of the free bit and the set of realised types
above a maximal failure. Diamond records only use the current type. -/
namespace IK.Types
open F Polarity Classical Status Profiles
variable {α : Type} {S : List (F α)} {p c : F α}
  {M N : Model (F α)} {x : M.W} {y : N.W}

def Last (M : Model (F α)) (x : M.W) (c : F α) :=
  ¬ M.V c x ∧ ∀ z, M.le x z → ¬ M.V c z → M.le z x

theorem maximal {n} (fin : Covered M n) (no : ¬ M.V c x) :
    ∃ z, M.le x z ∧ Last M z c := by
  obtain ⟨l,_,all⟩ := fin
  suffices ∀ s : List M.W, ∀ u, ¬M.V c u → ∃ z, M.le u z ∧ ¬M.V c z ∧
      ∀ a ∈ s, M.le z a → ¬M.V c a → M.le a z by
    obtain ⟨z,e,h,t⟩ := this l x no
    exact ⟨z,e,h,fun a => t a (all a)⟩
  intro s
  induction s with
  | nil => exact fun u h => ⟨u,M.refl _,h,by simp⟩
  | cons a t ih =>
    intro u h
    by_cases g : M.le u a ∧ ¬M.V c a
    · obtain ⟨z,e,m,j⟩ := ih a g.2
      refine ⟨z,M.trans g.1 e,m,?_⟩
      intro b r l n
      rcases List.mem_cons.mp r with rfl|k
      · exact e
      · exact j b k l n
    · obtain ⟨z,e,m,j⟩ := ih u h
      refine ⟨z,e,m,?_⟩
      intro b r l n
      rcases List.mem_cons.mp r with rfl|k
      · exact False.elim (g ⟨M.trans e l,n⟩)
      · exact j b k l n

def Spectrum (M : Model (F α)) (x : M.W) (c p : F α) (s : Status) :=
  ∃ z, M.le x z ∧ M.V c z ∧ state M z p = s

theorem spectrum_yes (e : Spectrum M x c p dense ∨ Spectrum M x c p mixed) :
    Spectrum M x c p yes := by
  have g (t) (h : Spectrum M x c p t) (u : t ≠ zero) : Spectrum M x c p yes := by
    obtain ⟨z,l,v,f⟩ := h
    apply byContradiction
    intro w
    exact u (f.symm.trans (zero_iff.mpr (fun a b d =>
      w ⟨a,M.trans l b,M.mono b v,yes_iff.mpr d⟩)))
  exact e.elim (fun h => g _ h (by decide)) (fun h => g _ h (by decide))

theorem spectrum_zero (e : Spectrum M x c p mixed) : Spectrum M x c p zero := by
  obtain ⟨z,l,v,f⟩ := e
  apply byContradiction
  intro w
  have h : D M z p := fun a b u => w ⟨a,M.trans l b,M.mono b v,zero_iff.mpr u⟩
  have := dense_iff.mpr h
  simp [f] at this

abbrev Mark := Bool × Bool × Bool × Bool × Bool
def marks : List Mark :=
  [(true,false,false,false,false), (true,true,false,false,false),
   (false,false,false,false,false), (false,false,true,false,false),
   (false,true,false,false,false), (false,true,false,true,false),
   (false,true,true,false,false), (false,true,true,true,false),
   (false,true,true,false,true), (false,true,true,true,true)]

theorem marks_complete : ∀ a b c d e : Bool,
    (a = true → c = false ∧ d = false ∧ e = false) →
    (d = true → b = true) → (e = true → b = true ∧ c = true) →
    (a,b,c,d,e) ∈ marks := by
  intro a b c d e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [marks]

noncomputable def record (M : Model (F α)) (x : M.W) (c p : F α) : Mark :=
  (decide (M.V p x),decide (Spectrum M x c p yes),decide (Spectrum M x c p zero),
    decide (Spectrum M x c p dense),decide (Spectrum M x c p mixed))

theorem record_mem (M : Model (F α)) (x : M.W) (c p : F α) : record M x c p ∈ marks := by
  apply marks_complete
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  · intro v
    have g (s) (e : Spectrum M x c p s) : s = yes := by
      obtain ⟨z,l,_,rfl⟩ := e
      exact yes_iff.mpr (M.mono l v)
    exact ⟨fun h => Status.noConfusion (g _ h),fun h => Status.noConfusion (g _ h),fun h => Status.noConfusion (g _ h)⟩
  · intro h
    exact decide_eq_true (spectrum_yes (.inl (of_decide_eq_true h)))
  · intro h
    have k := of_decide_eq_true h
    exact ⟨decide_eq_true (spectrum_yes (.inr k)),decide_eq_true (spectrum_zero k)⟩

theorem record_eq (e : record M x c p = record N y c p) :
    (M.V p x ↔ N.V p y) ∧ ∀ t, Spectrum M x c p t ↔ Spectrum N y c p t := by
  simp only [record,Prod.mk.injEq,decide_eq_decide] at e
  exact ⟨e.1,by rintro (_|_|_|_); exact e.2.1; exact e.2.2.1; exact e.2.2.2.1; exact e.2.2.2.2⟩

def Match (S : List (F α)) (c : F α) (M N : Model (F α)) (x : M.W) (y : N.W) :=
  ∀ z, M.le x z → M.V c z → ∃ w, N.le y w ∧ Agree S M N z w

theorem record_match (rest : Rest S c p) (e : record M x c p = record N y c p) :
    Match S c M N x y := by
  intro z l v
  obtain ⟨w,j,u,h⟩ := ((record_eq e).2 (state M z p)).mp ⟨z,l,v,rfl⟩
  exact ⟨w,j,one_name rest v u h.symm⟩

theorem arrow_here {a b : F (F α)} (u : Last M x c) (v : Match S c M N x y)
    {s t} (sa : Signed S s a) (sb : Signed S t b)
    (ia : M.sat a x ↔ N.sat a y) (ib : M.sat b x ↔ N.sat b y)
    (h : N.sat (impl a b) y) : M.sat (impl a b) x := by
  intro z l g
  by_cases k : M.V c z
  · obtain ⟨w,j,f⟩ := v z l k
    exact (f sb).mpr (h w j ((f sa).mp g))
  · exact M.persist b l (ib.mpr (h y (N.refl _) (ia.mp (M.persist a (u.2 z l k) g))))

theorem last_agree (u : Last M x c) (v : Last N y c)
    (bits : ∀ a ∈ S, Modal a → (M.V a x ↔ N.V a y))
    (f : Match S c M N x y) (g : Match S c N M y x) : Agree S M N x y := by
  intro a b s
  induction s with
  | tt => exact ⟨fun _ => N.always,fun _ => M.always⟩
  | ff => exact Iff.rfl
  | bx k | dm k => exact bits _ k trivial
  | both _ _ i j => exact and_congr i j
  | either _ _ i j => exact or_congr i j
  | arrow a b i j =>
    exact ⟨arrow_here v g a b i.symm j.symm,arrow_here u f a b i j⟩

theorem two_names (rest : Rest S c p) (u : Last M x c) (v : Last N y c)
    (e : record M x c p = record N y c p) : Agree S M N x y := by
  refine last_agree u v ?_ (record_match rest e) (record_match rest e.symm)
  intro a m name
  rcases rest a m name with rfl|rfl
  · exact iff_of_false u.1 v.1
  · exact (record_eq e).1
end IK.Types
