import IK.Template
namespace IK.Tile
open F Select
variable {γ : Type} {m i j : Nat} {G : Game γ} {M : Model (Flag γ)} {x : M.W}

def Local (G : Game γ) (m : Nat) (M : Model (Flag γ)) (x : M.W) (i j : Nat) :=
  let P := board G m
  (i = 0 → M.sat (P.beginAt i) x) ∧ M.sat (excl P i) x ∧
  (j = i+1 → M.sat (two P i [j]) x) ∧
  (i = size m-1 → M.sat (two P i []) x) ∧
  ∀ t ∈ G.bans, Cond.holds i j t.1 → M.sat (pairBan P i j t.2.1 t.2.2) x

theorem at_pair (h : 0 < m) (a : i < size m) (b : j < size m) :
    (readAt M m i j).sat (template G m) x ↔ Local G m M x i j := by
  let P := pattern G m
  let Q := board G m
  have t : Link M m i j (two P false [true]) (two Q i [j]) := moves M G a b [true]
  have z : Link M m i j (two P false []) (two Q i []) := moves M G a b []
  unfold template Local
  dsimp only
  rw [Model.sat,guarded M a b (beginAt M G a b),Model.sat,unq M G a b x,Model.sat,
      guarded M a b t,Model.sat,guarded M a b z,each_sat,
      Cond.const_iff _ _ a b,Cond.inc_iff h a b,Cond.const_iff _ _ a b]
  simp only [addr,Bool.false_eq_true,if_false,if_true]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun u => imp_congr Iff.rfl (guarded M a b (table M G a b _ _) x)))))

theorem instantiated (h : 0 < m) :
    (∀ w, w < 2^(m+m) → (atWord M w (m+m)).sat (template G m) x) ↔ Duties G m M x := by
  constructor
  · intro t
    have d (i j) (a : i < size m) (b : j < size m) :=
      (at_pair (G:=G) (M:=M) (x:=x) h a b).mp (t _ (packed a b))
    have p := pos m
    exact ⟨(d 0 0 p p).1 rfl,fun i a => (d i 0 a p).2.1,
      fun i a => (d i (i+1) (by omega) a).2.2.1 rfl,
      (d (size m-1) 0 (by omega) p).2.2.2.1 rfl,
      fun i a j b => (d i j a b).2.2.2.2⟩
  · intro t w l
    obtain ⟨a,b⟩ := halves l
    rw [← unpack m w]
    apply (at_pair h a b).mpr
    exact ⟨fun e => by rw [e]; exact t.1,t.2.1 _ a,fun e => by rw [e] at b ⊢; exact t.2.2.1 _ b,
      fun e => by rw [e]; exact t.2.2.2.1,t.2.2.2.2 _ a _ b⟩

theorem schedule (t : Duties G m M x) (k n : Nat) (e : k+n = size m) :
    (board G m).Schedule M x (List.range' k n) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    rw [List.range'_succ,Play.Schedule]
    have g := each_sat.mp (t.2.1 k (by omega))
    refine ⟨?_,fun a ma b mb => each_sat.mp (g a ma) b mb,ih (k+1) (by omega)⟩
    intro u
    cases n with
    | zero =>
      have q := t.2.2.2.1
      rw [show size m-1 = k by omega] at q
      cases u; exact q.1; exact q.2
    | succ n =>
      have q := t.2.2.1 k (by omega)
      rw [List.range'_succ]
      cases u <;> first | exact q.1 | exact q.2

def payoff (G : Game γ) (h : Play.Hist Nat γ) :=
  ∀ r ∈ h, ∀ s ∈ h, ∀ t ∈ G.bans, Cond.holds r.1 s.1 t.1 →
    t.2.1 = r.2 → t.2.2 = s.2 → False

def win (G : Game γ) (m : Nat) := (board G m).Wins (payoff G) (List.range (size m)) []

theorem winning (t : Duties G m M x) (f : ¬ M.V Flag.start x) :
    win G m ∧ ∃ l : List M.W, l.length = 2^(size m) ∧ l.Pairwise (Play.Inc M) ∧
      ∀ y ∈ l, M.le x y := by
  have h := schedule t 0 (size m) (Nat.zero_add _)
  let n := size m-1
  have e : size m = n+1 := by have := pos m; unfold n; omega
  rw [e,List.range'_succ] at h
  let pay : Play.Hist Nat γ → Prop := fun a =>
    ∀ r ∈ a, r.1 < size m → ∀ s ∈ a, s.1 < size m → ∀ z ∈ G.bans,
      Cond.holds r.1 s.1 z.1 → z.2.1 = r.2 → z.2.2 = s.2 → False
  have terminal : ∀ y, M.le x y → (board G m).Current M y [] → ∀ a,
      (board G m).Records M y a → pay a := by
    intro y l g a v r u i s w j z b q p k
    have ban := t.2.2.2.2 _ i _ j z b q
    unfold pairBan at ban
    rw [p,k] at ban
    exact g.2.1 (ban y l ⟨g.2.2,v r u,v s w⟩)
  have st := mt (t.1 x (M.refl _)) f
  obtain ⟨y,xy,act,miss⟩ := fail_imp st
  obtain ⟨q,l,a,b,ab⟩ := (board G m).extract pay terminal (0::List.range' (0+1) n) [] h xy
    ⟨act,fun u => miss (.inl u),fun u => miss (.inr u)⟩ (by intro a ha; simp at ha)
  have lift (z : List Nat) (v : ∀ i ∈ z, i < size m) (a : Play.Hist Nat γ)
      (u : ∀ r ∈ a, r.1 < size m) (p : (board G m).Wins pay z a) :
      (board G m).Wins (payoff G) z a := by
    induction z generalizing a with
    | nil => exact fun r i s j => p r i (u _ i) s j (u _ j)
    | cons i z ih =>
      intro d
      obtain ⟨r,k,g⟩ := p d
      refine ⟨r,k,ih (fun _ m => v _ (List.mem_cons_of_mem _ m)) _ ?_ g⟩
      intro r m
      rcases List.mem_cons.mp m with rfl|u'
      · exact v _ List.mem_cons_self
      · exact u _ u'
  refine ⟨?_,l,by rw [List.length_cons,List.length_range'] at a; rw [e]; exact a,b,
    fun v u => M.trans xy (ab v u).1⟩
  apply lift _ (fun _ m => List.mem_range.mp m) _ (by simp)
  rwa [List.range_eq_range',e,List.range'_succ]
end IK.Tile
