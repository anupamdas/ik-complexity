import IK.TwinCompile
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d i j : Nat} {s : A} {o : M.W} {l : Tasks}
theorem track_pure (f b) : (track f b).md = 0 := by
    have e (k : List (Letter Bool)) : (someF k V).md = 0 := by
      induction k with
      | nil => rfl
      | cons a t ih => exact (show max 0 (someF t V).md = 0 by rw [ih]; rfl)
    exact e _
theorem last_pure (m d) : (last m d).md = 0 := by
    cases d
    · exact addr_pure _ _ _
    · rfl
theorem qual_pure (m d) (j : Tag) : (qual m d j).md = 0 := by
    cases j <;> simp [qual,all,on,Samples.allOf,I,Z,md,top,track_pure,last_pure]
theorem unique_pure (d) : (uniqueV d).md = 0 := by
    unfold uniqueV all on Samples.allOf
    simp only [md,I,Z,top]
    have a (k r : List (Letter Bool)) :
        (each k fun p => each r fun q =>
          if p = q then (top : F A) else impl (conj (V p) (V q)) (Z d)).md = 0 := by
      apply each_pure; intro p _; apply each_pure; intro v _
      split <;> rfl
    simp only [Z,top] at a; rw [a]; rfl

theorem issued_pure (q : Safe l) (m d) : (issued m d l).md = 0 := by
  have a : (each l fun a =>
        impl (conj (mark .done) (conj ((mark .done).rename up)
          (conj (qual m d a.1) ((qual m d a.2.1).rename up))))
          (disj ((mark .spent).rename up) (sub (abbreviated d) a.2.2))).md = 0 := by
    apply each_pure
    intro a b
    have r : (sub (abbreviated d) a.2.2).md = 0 := by
      apply sub_pure _ _ (q a b)
      rintro (_|⟨_|_,_⟩) <;>
        simp [abbreviated,short,Samples.matchBits,Samples.onLive,Samples.allOf,P,Z,I,top,md,track_pure]
    simp [md,r,qual_pure,mark]
  unfold issued
  unfold mark at a
  simp only [md,a,gated,md_rename,top,mark,unique_pure]; rfl

theorem lift_all (q : Pure l') (v : All m d l' M o) :
    All m d l' (view (seed M m d s) up) (o,none) :=
  fun i a j t b => (lifted _ (ext_pure _ _ _ (q j t)) none o).mpr (v i a j t b)

theorem lift_dense (v : Dense m d M o) (p : Option (History m d)) :
    Dense m d (view (seed M m d s) up) (o,p) := by
  intro i a
  obtain ⟨x,e,r,h⟩ := v i a
  exact ⟨(x,p),⟨e,(prefixOrder m d).refl p⟩,r,(lifted _ (addr_pure ..) p x).mpr h⟩

theorem lift_rep (v : Rep M o m d i) (p : Option (History m d)) :
    Rep (view (seed M m d s) up) (o,p) m d i := by
  refine ⟨?_,?_,(lifted _ (unique_pure d) p o).mpr v.single⟩
  · rintro r a ⟨x,t⟩ e f
    obtain ⟨w,u,b⟩ := v.total r a x e.1 f
    exact ⟨w,u,(lifted _ (addr_pure ..) t x).mpr b⟩
  · rintro k a ⟨x,t⟩ e f
    have r := (Corr.read _).mpr f.2
    exact v.enc k a x e.1 ⟨f.1,(Corr.read _).mp ((lifted _ (addr_pure ..) t x).mp r)⟩

abbrev pairModel (M : Model A) (m d) (s) := seed (seed M m d s) m d start
theorem pair_ready (h : 0 < m) (g : Good M o m (d+1) s) :
    All m d (twin d) (pairModel M m d s) ((o,none),none) :=
  (old_iff (seed_ready h (inherited g))).mpr (lift_all (inner_pure d) (seed_ready h g))

theorem lifted_twice (a : F A) (z : a.md = 0) (p q : Option (History m d)) (x : M.W) :
    (twice (pairModel M m d s)).sat a ((x,p),q) ↔ M.sat a x := by
  have e := lifted (M:=seed M m d s) (s:=start) (a.rename up) (by rwa [md_rename]) q (x,p)
  rw [rename_sat,rename_sat] at e
  exact e.trans (lifted _ z p x)

theorem twin_check (h : 0 < m) (q : Safe l) (g : Good M o m (d+1) s)
    (b : Both m d l M o) :
    (pairModel M m d s).sat (conj link (issued m d l)) ((o,none),none) := by
  have g1 := g.restrict (Nat.le_succ d)
  have g2 := inherited (d:=d) g1
  refine ⟨fun _ _ h => h,issued_iff.mpr ⟨?_,?_,?_⟩⟩
  · rintro ⟨z,_|p⟩ _ ⟨t,f⟩
    · exact False.elim t
    have e : z = (o,none) := Classical.byContradiction fun v => f ((g2.fresh _).mpr v)
    subst z; exact consistent g2 p
  · rintro ⟨⟨x,_|p⟩,r⟩ _ ⟨t,f⟩
    · exact False.elim t
    have e : x = o := Classical.byContradiction fun v => f ((g.fresh _).mpr v)
    subst x
    exact (lifted _ (unique_pure d) r _).mpr (consistent g1 p)
  · rintro ⟨⟨x,_|p⟩,_|r⟩ _ t ⟨a,f⟩ <;> first | exact False.elim t | exact False.elim a | skip
    have e : x = o := Classical.byContradiction fun v => f ((g.fresh _).mpr v)
    subst x
    obtain ⟨i,u,w⟩ := completed h g2 r t
    obtain ⟨j,v,z⟩ := completed h g1 p a
    have wx : Rep (pairModel M m d s) ((o,some p),some r) m d i := w.more ⟨⟨M.refl _,trivial⟩,r.refl⟩
    have wy := lift_rep (s:=start) z (some r)
    have dense : Dense m d (pairModel M m d s) ((o,some p),some r) := by
      intro k t
      obtain ⟨y,l,u,g⟩ := live_dense g1 p k t
      exact ⟨(y,some r),⟨l,r.refl⟩,u,(seed_addr ..).mpr g⟩
    intro task k l1 l2
    have c := wx.necessary _ u dense l1
    have e := wy.necessary _ v (lift_dense (live_dense g1 p) _) l2
    exact (resolve_both wx wy _ (q task k)).mpr
      ((lifted_twice _ (sub_pure _ (act_pure m d i j) (q task k)) (some p) (some r) o).mpr
        (b i u j v task k c e))
end IK.Rank
