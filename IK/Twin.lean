import IK.RankLower
/-! Fusing two selections into one modal layer. The first play is
unspent only while the older copy has not started. The second play
extends its completion by intuitionistic moves. -/
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d i w : Nat} {x y : M.W} {l : Jobs}
def older (j : Job) : Job := (j.1,j.2.rename (Sum.map up id))
def twin (d) := inner d ++ (inner d).map older

theorem twin_pure (d) : Pure (twin d) := by
  intro j u
  rcases List.mem_append.mp u with h|h
  · exact inner_pure d j h
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp h
  exact (md_rename ..).trans (inner_pure d _ b)

theorem old_iff (z : All m d (inner d) M x) :
    All m d (twin d) M x ↔ All m d (inner d) (view M up) x := by
  have eq (i) (j : Job) (a : j ∈ inner d) :
      M.sat (ext m d i (older j)) x ↔ (view M up).sat (ext m d i j) x := by
    let r : Span M (view M up) :=
      ⟨Eq,by rintro x _ t rfl e; exact ⟨t,rfl,e⟩,by rintro x _ t rfl e; exact ⟨t,rfl,e⟩⟩
    have merge (f : T → F A) (b : F T) :
        sub f (b.rename (Sum.map up id)) = sub (fun t => f (Sum.map up id t)) b := by
      induction b <;> simp [sub,F.rename, *]
    simp only [ext,older,inst,merge]
    apply r.subst _ _ _ (inner_pure d j a) _ (show r.rel x x from rfl)
    rintro u _ rfl (p|b) _
    · exact Iff.rfl
    · exact addr_view .. 
  constructor
  · intro h i b j a n
    exact (eq i j a).mp (h i b (older j) (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨_,a,rfl⟩))) n)
  · intro h i b j a n
    rcases List.mem_append.mp a with t|t
    · exact z _ b _ t n
    obtain ⟨j,aj,rfl⟩ := List.mem_map.mp t
    exact (eq i j aj).mpr (h i b j aj n)

def coord (m d k w : Nat) :=
  each (List.range (count m d)) fun i => on d (addr m d i) (P k (w.testBit i))
def short (d k : Nat) (b : Bool) :=
  Samples.matchBits (I d) (Z d) (P k) (track (if b then next else Prod.fst))
def bump (n i : Nat) (b : Bool) := if b then (i+1)%n else i
theorem coord_iff {k} : M.sat (coord m d k w) x ↔
    ∀ j, j < count m d → M.sat (on d (addr m d j) (P k (w.testBit j))) x := by
  rw [coord,each_sat]; simp only [List.mem_range]

theorem coord_view (m d k i) (M : Model A) (x : M.W) :
    M.sat (coord m d k i) x ↔ (view M up).sat (coord m d k i) x := by
  rw [coord_iff,coord_iff]
  apply forall_congr'; intro j; apply imp_congr Iff.rfl
  rw [on_iff,on_iff]
  exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr Iff.rfl
    (imp_congr (addr_view ..) Iff.rfl))

theorem Rep.coordinates (h : Rep M x m d w) (k) (b : Bool) :
    M.sat (short d k b) x ↔ M.sat (coord m d k (bump (count m (d+1)) w b)) x := by
  let f : Letter Bool → Bool := if b then next else Prod.fst
  let v := bump (count m (d+1)) w b
  have z (i) (a : i < count m d) : f (digit w i) = v.testBit i := by
    cases b
    · rfl
    · change next (digit w i) = ((w+1)%2^(count m d)).testBit i
      simp [successor,a]
  rw [coord_iff]
  change M.sat (all d (disj (conj (P k false) (track f false))
    (conj (P k true) (track f true)))) x ↔ _
  rw [all_iff]
  constructor
  · intro t i a
    apply on_iff.mpr
    intro y l u g
    have e := h.digit_at f false l u a g
    have j := h.digit_at f true l u a g
    rw [z i a] at e j
    rcases t y l u with ⟨p,q⟩|⟨p,q⟩
    · rw [e.mp q]; exact p
    · rw [j.mp q]; exact p
  · intro t y l u
    obtain ⟨i,a,g⟩ := h.total d (Nat.le_refl _) y l u
    have p := on_iff.mp (t i a) y l u g
    rw [← z i a] at p
    cases e : f (digit w i)
    · rw [e] at p; exact .inl ⟨p,(h.digit_at _ _ l u a g).mpr e⟩
    · rw [e] at p; exact .inr ⟨p,(h.digit_at _ _ l u a g).mpr e⟩
end IK.Rank
