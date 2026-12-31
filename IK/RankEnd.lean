import IK.RankSeed
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d : Nat} {s : A} {o : M.W} {l : Jobs}

theorem consistent (g : Good M o m d s) (p : History m d) :
    (seed M m d s).sat (uniqueV d) (o,some p) := by
  apply unique_iff.mpr
  rintro ⟨x,_|q⟩ e u a b f j
  · exact False.elim e.2
  obtain ⟨i,hi,t,v⟩ := f
  obtain ⟨k,hk,y,z⟩ := j
  have eq := g.single d (Nat.le_refl _) x e.1 u i hi k hk t y
  subst k
  exact q.single _ _ _ v z

theorem completed (h : 0 < m) (g : Good M o m d s)
    (p : History m d) (e : p.k = count m d) :
    ∃ w, w < count m (d+1) ∧ Rep (seed M m d s) (o,some p) m d w := by
  have q (i) : ∃ a : Letter Bool, i < count m d →
      a.2 ∈ (game (width m d)).tiles ∧ (i,a) ∈ p.h := by
    by_cases b : i < count m d
    · obtain ⟨a,t⟩ := p.total i (by omega)
      exact ⟨a,fun _ => t⟩
    · exact ⟨(false,false),fun u => (b u).elim⟩
  obtain ⟨f,t⟩ := Classical.skolem.mp q
  obtain ⟨w,a,u⟩ := Double.put_bits (fun i => (f i).1) (count m d)
  let r := stage g (Nat.le_refl _)
  have z := width_pos h d
  refine ⟨w,a,(inherited g).total.more (r.above p),?_,consistent g p⟩
  apply recover z (r.duties (strategy z)) (r.above p)
    ⟨r.running p,r.live p,(r.ended p).mpr e⟩
  intro i b
  rw [u i b]
  exact ⟨(f i).2,(t i b).1,(r.record p i b _ _).mpr (t i b).2⟩

theorem live_dense (g : Good M o m d s) (p : History m d) :
    Dense m d (seed M m d s) (o,some p) := by
  intro i a
  obtain ⟨x,e,u,f⟩ := g.dense d (Nat.le_refl _) i a
  exact ⟨(x,some p),⟨e,p.refl⟩,u,(seed_addr ..).mpr f⟩

theorem seed_check (h : 0 < m) (q : Pure l) (g : Good M o m (d+1) s)
    (b : All m (d+1) l M o) : (seed M m d s).sat (check m d l) (o,none) := by
  apply check_iff.mpr
  rintro ⟨x,_|p⟩ _ ⟨e,t⟩
  · exact False.elim e
  have z : x = o := Classical.byContradiction fun v => t ((g.fresh x).mpr v)
  subst x
  have gg := g.restrict (Nat.le_succ d)
  obtain ⟨w,a,r⟩ := completed h gg p e
  refine ⟨r.single,?_⟩
  intro j u f
  have c := r.necessary _ a (live_dense gg p) f
  exact (r.resolve _ (q j u)).mpr
    ((lifted _ (ext_pure _ _ _ (q j u)) (some p) o).mpr (b w a j u c))

theorem check_pure (q : Pure l) (m d) : (check m d l).md = 0 := by
  have tr (f b) : (track f b).md = 0 := by
    have e (k : List (Letter Bool)) : (someF k V).md = 0 := by
      induction k with
      | nil => rfl
      | cons a t ih => exact (show max 0 (someF t V).md = 0 by rw [ih]; rfl)
    exact e _
  have g : (last m d).md = 0 := by
    cases d
    · exact addr_pure _ _ _
    · rfl
  have el (j : Tag) : (qual m d j).md = 0 := by
    cases j <;> simp [qual,all,on,Samples.allOf,I,Z,md,top,tr,g]
  have u : (uniqueV d).md = 0 := by
    unfold uniqueV all on Samples.allOf
    simp only [md,I,Z,top]
    have a (k r : List (Letter Bool)) :
        (each k fun p => each r fun q =>
          if p = q then (top : F A) else impl (conj (V p) (V q)) (Z d)).md = 0 := by
      apply each_pure; intro p _; apply each_pure; intro v _
      split <;> rfl
    simp only [Z,top] at a; rw [a]; rfl
  have i (j) (b : j ∈ l) : (inside d j).md = 0 := by
    apply sub_pure _ _ (q j b)
    rintro (p|v)
    · rfl
    · simp [inp,Sum.elim,same,Samples.matchBits,Samples.onLive,Samples.allOf,P,Z,I,top,md,tr]
  have a : (each l fun j => gated (qual m d j.1) (inside d j)).md = 0 := by
    apply each_pure; intro j b; simp [gated,mark,md,el,i _ b]
  rw [check,md,a]; simp [gated,mark,md,top,u]
end IK.Rank
