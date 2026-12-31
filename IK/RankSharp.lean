import IK.RankLen
/-! Unconditional sharpness at every rank. The antichain is above one
point, so the converse of the guard translation preserves all of it. -/
namespace IK.Rank
open Select F Profiles
variable {m d : Nat}

theorem sharp (h : 0 < m) (d : Nat) :
    ∃ a : F (Var A), a.md = d+1 ∧ a.len ≤ bound m d+2 ∧ ¬ Valid .k a ∧
      Frontier.Has a (tower (a.len+3) (d+2)) ∧ Frontier.Wide a (tower m (d+2)) := by
  obtain ⟨e,k⟩ := syntax_bound m d
  have t := nonvalid h d
  have u := Frontier.cover t
  rw [e] at u
  refine ⟨Rank.query m d,e,k,t,u,?_⟩
  intro M x f
  obtain ⟨ys,l,a,_⟩ := harvest h d f
  exact ⟨ys,l,a⟩

theorem protected_width (h : 0 < m) (d : Nat) :
    Frontier.Wide (guard 0 (Rank.query m d)) (tower m (d+2)) := by
  intro M x f
  have t := mt (filtered_truth M (Rank.query m d) 0 x).mp f
  obtain ⟨l,a,b,c⟩ := harvest h d t
  refine ⟨l.map Prod.snd,by rwa [List.length_map],List.pairwise_map.mpr ?_⟩
  apply List.Pairwise.imp_of_mem _ b
  intro p q u v g
  have eq := (c p u).1.symm.trans (c q v).1
  exact ⟨fun t => g.1 ⟨eq,t⟩,fun t => g.2 ⟨eq.symm,t⟩⟩

abbrev Target := F (Alphabet (Var A))
def narrow (m d : Nat) := flat (guard 0 (Rank.query m d))

theorem trans_width (h : 0 < m) (d : Nat) (N : Model Target) (t : N.Tr) {x}
    (b : ¬ N.sat (narrow m d) x) :
    ∃ ys : List N.W, ys.length = tower m (d+2) ∧ ys.Pairwise (Play.Inc N) := by
  obtain ⟨v,_,g,f⟩ := fail_imp b
  let a := guard 0 (Rank.query m d)
  have z : ¬ (strip N).sat a v :=
    mt (definitions_truth N t a v g a (mem_subs _) v (.inl (N.refl _))).mpr f
  exact protected_width h d _ _ z

theorem narrow_length (m d) : (narrow m d).md ≤ 2 ∧
    (narrow m d).len ≤ 72*(bound m d+2)+10 := by
  obtain ⟨_,u,v⟩ := depth_two_reduction (L:=.k4) (by decide) (Rank.query m d)
  have := (syntax_bound m d).2
  exact ⟨u,Nat.le_trans v (by omega)⟩

theorem finite_example (h : 0 < m) (d) :
    ∃ N : Model Target, (∀ L, Fits L N) ∧ (∃ n, Covered N n) ∧
      ∃ x, ¬N.sat (narrow m d) x := by
  obtain ⟨M,c,x,f⟩ := Frontier.cover (nonvalid h d)
  obtain ⟨N,g,t,r⟩ := finite_forward _ M c x f
  exact ⟨N,g,⟨_,t⟩,r⟩

theorem large (h : 0 < m) (d : Nat) (N : Model Target) (t : N.Tr) {n}
    (c : Covered N n) {x} (b : ¬ N.sat (narrow m d) x) : tower m (d+2) ≤ n := by
  obtain ⟨ys,a,j⟩ := trans_width h d N t b
  obtain ⟨l,p,g⟩ := c
  have r : ys.Nodup := by
    apply List.Pairwise.imp _ j
    intro x y g h
    subst y
    exact g.1 (N.refl x)
  rw [← a]; exact Nat.le_trans (Diagram.nodup_le r (fun z _ => g z)) p
end IK.Rank
