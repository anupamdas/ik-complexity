import IK.ExactCount
import IK.ProofCloseTypes

/-! The two supplementary enumerations count distinct points.
These are coordinates of the finite implementation, independently
of the witness used in the proof for arbitrary n. -/
namespace IK.Exact.Enumeration
open Profiles
variable {α β γ : Type} {l : List α} {r : List β} {n i : Nat}

private theorem mapped {f : α → β} (u : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {_ _} a b e w => e (inj _ a _ b w)) u)

private theorem flat {f : α → List β} (u : l.Nodup)
    (v : ∀ a ∈ l, (f a).Nodup)
    (inj : ∀ a b x, x ∈ f a → x ∈ f b → a = b) : (l.flatMap f).Nodup :=
  List.pairwise_flatMap.mpr ⟨v,List.Pairwise.imp
    (by intro a b t x h y k j; subst y; exact t (inj a b x h k)) u⟩

private theorem product {f : α → β → γ} (u : l.Nodup) (t : r.Nodup)
    (inj : ∀ a b c d, f a b = f c d → a = c ∧ b = d) : (cross f l r).Nodup := by
  apply flat u
  · intro a _; exact mapped t (fun _ _ _ _ q => (inj _ _ _ _ q).2)
  · intro a c x p q
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨d,_,e⟩ := List.mem_map.mp q
    exact (inj _ _ _ _ e.symm).1

private theorem subset_in {s : List α} (e : s ∈ subsets l) : s ⊆ l := by
  induction l generalizing s with
  | nil => simp [subsets] at e; simp [e]
  | cons a l ih =>
    rw [subsets,List.mem_append] at e
    rcases e with e|e
    · exact fun _ u => List.mem_cons_of_mem _ (ih e u)
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp e
    exact fun _ u => List.mem_cons.mpr ((List.mem_cons.mp u).imp id (fun v => ih m v))

private theorem subset_nd (u : l.Nodup) : (subsets l).Nodup := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    obtain ⟨e,g⟩ := List.nodup_cons.mp u
    rw [subsets]
    refine List.pairwise_append.mpr ⟨ih g,mapped (ih g) (by simp),?_⟩
    rintro x h y t rfl
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp t
    exact e (subset_in h List.mem_cons_self)

theorem words_nd (n) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]; exact product (by simp [bs]) ih (by simp)

theorem words_len {w} (h : w ∈ words n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [words] at h; simp [h]
  | succ n ih =>
    obtain ⟨a,_,t⟩ := List.mem_flatMap.mp h
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp t
    exact congrArg Nat.succ (ih m)

theorem nonempty_nd (n) : (nonempty n).Nodup :=
  flat List.nodup_range (fun _ _ => words_nd _) (fun _ _ _ u v =>
    Nat.succ.inj ((words_len u).symm.trans (words_len v)))

theorem full_nd (n) : (full n).Nodup := by
  unfold full
  rw [List.map_map]
  apply mapped (nonempty_nd n)
  intro x _ y _ e
  have t := congrArg (List.map Prod.snd) e
  simpa [List.map_map,Function.comp_def,List.zipIdx_map_fst] using t

theorem partials_nd (n r) : (partials n r).Nodup := by
  unfold partials
  apply flat (List.Pairwise.filter _ (subset_nd List.nodup_range))
  · intro a m
    apply mapped (words_nd _)
    intro x h y k t
    have q := congrArg (List.map Prod.snd) t
    rwa [List.map_snd_zip (Nat.le_of_eq (words_len h)),
      List.map_snd_zip (Nat.le_of_eq (words_len k))] at q
  · intro a b x p q
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp p
    obtain ⟨v,t,e⟩ := List.mem_map.mp q
    have j := congrArg (List.map Prod.fst) e.symm
    rwa [List.map_fst_zip (Nat.le_of_eq (words_len h).symm),
      List.map_fst_zip (Nat.le_of_eq (words_len t).symm)] at j

theorem rows_nd (n k) : (rows n k).Nodup := by
  apply product (List.nodup_range' ..) _ (by simp)
  apply List.nodup_cons.mpr
  refine ⟨?_,nonempty_nd _⟩
  intro t
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp t
  have q := words_len e
  simp at q

private theorem loc {x : Point} {l : List Copy} {k}
    (h : x ∈ cross (fun c w => (i,c,w)) l (rows n k)) : x.1 = i ∧ x.2.1 ∈ l := by
  obtain ⟨c,m,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,m⟩

theorem level_nd (n i) : (level n i).Nodup := by
  have g : (own n i).Nodup := by unfold own; split; exact full_nd _; exact partials_nd ..
  have r (l : List Copy) (k) (u : l.Nodup) :
      (cross (fun c w => (i,c,w)) l (rows n k)).Nodup :=
    product u (rows_nd n k) (by simp)
  unfold level; dsimp only
  apply List.pairwise_append.mpr
  refine ⟨?_,r _ _ (by simp),?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,r _ _ (mapped (full_nd _) (by simp)),?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨r _ _ (by simp),r _ _ (mapped g (by simp)),?_⟩
      rintro x h y k rfl
      obtain ⟨v,_,e⟩ := List.mem_map.mp (loc k).2
      rw [List.mem_singleton.mp (loc h).2] at e
      contradiction
    · rintro x h y k rfl
      obtain ⟨v,_,e⟩ := List.mem_map.mp (loc k).2
      rcases List.mem_append.mp h with u|u
      · rw [List.mem_singleton.mp (loc u).2] at e; contradiction
      · obtain ⟨w,_,q⟩ := List.mem_map.mp (loc u).2
        rw [← q] at e; contradiction
  · rintro x h y k rfl
    have e := List.mem_singleton.mp (loc k).2
    rcases List.mem_append.mp h with u|u
    · rcases List.mem_append.mp u with v|v
      · rw [List.mem_singleton.mp (loc v).2] at e; contradiction
      · obtain ⟨w,_,q⟩ := List.mem_map.mp (loc v).2
        rw [← q] at e; contradiction
    · obtain ⟨w,_,q⟩ := List.mem_map.mp (loc u).2
      rw [← q] at e; contradiction

theorem points_nd (n) : (points n).Nodup := by
  apply flat List.nodup_range (fun _ _ => level_nd ..)
  have ix (i : Nat) (x : Point) (e : x ∈ level n i) : x.1 = i := by
    unfold level at e; dsimp only at e
    simp only [List.mem_append] at e
    rcases e with ((t|t)|t)|t <;> exact (loc t).1
  exact fun a b x h k => (ix a x h).symm.trans (ix b x k)

theorem distinct_counts :
    (points 1).Nodup ∧ (points 1).length = 150 ∧ (points 2).Nodup ∧ (points 2).length = 3878 :=
  ⟨points_nd _,point_counts.1,points_nd _,point_counts.2⟩
end IK.Exact.Enumeration
