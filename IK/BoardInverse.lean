import IK.BoardExtract
namespace IK.Rank.Board
open Tile F Select IPC Carry
variable {γ : Type} [DecidableEq γ] {M : Model A} {m d n i j r : Nat} {x : M.W}
  {B : Square γ}
omit [DecidableEq γ] in
theorem diag {p : Letter γ × Letter γ} (g : p ∈ B.pairs) : (p.1,p.1) ∈ B.pairs := by
  obtain ⟨a,t,k⟩ := List.mem_flatMap.mp g
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp k
  exact Profiles.cross_mem Prod.mk t t

set_option maxHeartbeats 800000 in
theorem inverse (t : Duties (B.game (N m d)) (N m d+N m d) (U B m d M) x) :
    Both m d (jobs B d) M x := by
  intro i a j b task k r s
  let n := N m d
  change i < size (N m d) at a
  change j < size (N m d) at b
  have v := t.2.2.2.2 _ (packed a b)
  have f (p : Place) : position n i j p < size (n+n) := packed (small a _) (small b _)
  have h := positive m d
  simp only [jobs,basics,List.mem_append,List.mem_map,List.mem_cons,List.mem_nil_iff] at k
  rcases k with ((((rfl|rfl|rfl|rfl|rfl|f')|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩
  · apply (Matches.beginAt B (j:=j) a M x).mpr
    change i = 0 at r; change j = 0 at s
    rw [r,s,show pack n 0 0 = 0 by simp [pack]]
    exact t.1
  · exact (Matches.unique B (j:=j) a M x).mpr (t.2.1 _ (packed a b))
  · apply (Matches.moves B (j:=j) a [east] M x).mpr
    change i+1 < size (N m d) at r
    simp only [List.map_cons,List.map_nil,right_step r]
    apply t.2.2.1; rw [← right_step r]; exact f _
  · apply (Matches.moves B (j:=j) a [wrap] M x).mpr
    change i = size (N m d)-1 at r; change j+1 < size (N m d) at s
    simp only [List.map_cons,List.map_nil,next_row r s]
    apply t.2.2.1; rw [← next_row r s]; exact f _
  · apply (Matches.moves B (j:=j) a [] M x).mpr
    change i = size (N m d)-1 at r; change j = size (N m d)-1 at s
    rw [r,s,last_index]; exact t.2.2.2.1
  · contradiction
  · obtain ⟨q,e⟩ := (invalid ..).mp hp
    apply (Matches.pair B (j:=j) a east p.1 p.2 M x).mpr
    change i+1 < size (N m d) at r
    have z : position n i j east = pack n (i+1) j := by
      change pack n ((i+1)%size n) j = _
      rw [Nat.mod_eq_of_lt r]
    rw [z]
    apply v _ (packed r b) (Cond.horizontal n,p) ((B.forbidden ..).mpr ⟨q,.inl ⟨rfl,e⟩⟩)
    exact (Cond.horizontal_iff h (packed a b) (packed r b)).mpr (by rw [lo_pack r,lo_pack a,hi_pack a,hi_pack r]; exact ⟨rfl,rfl⟩)
  · obtain ⟨q,e⟩ := (invalid ..).mp hp
    apply (Matches.pair B (j:=j) a north p.1 p.2 M x).mpr
    change j+1 < size (N m d) at s
    rw [above s]
    apply v _ (packed a s) (Cond.vertical n,p) ((B.forbidden ..).mpr ⟨q,.inr (.inl ⟨rfl,e⟩)⟩)
    exact (Cond.vertical_iff h (packed a b) (packed a s)).mpr (by rw [lo_pack a,lo_pack a,hi_pack a,hi_pack a]; exact ⟨rfl,rfl⟩)
  · obtain ⟨q,e⟩ := (invalid ..).mp hp
    apply (Matches.pair B (j:=j) a here p.1 p.1 M x).mpr
    apply v _ (packed a b) (Cond.constBits false false (n+n),p.1,p.1)
      ((B.forbidden ..).mpr ⟨diag q,.inr (.inr (.inl ⟨rfl,e⟩))⟩)
    exact (Cond.const_iff _ _ (packed a b) (packed a b)).mpr
      ((Tile.first_iff (N m d) (pack (N m d) i j)).mpr (by rw [lo_pack a,hi_pack a]; exact ⟨r,s⟩))
  · obtain ⟨q,e⟩ := (invalid ..).mp hp
    apply (Matches.pair B (j:=j) a here p.1 p.1 M x).mpr
    apply v _ (packed a b) (Cond.constBits false true (n+n),p.1,p.1)
      ((B.forbidden ..).mpr ⟨diag q,.inr (.inr (.inr ⟨rfl,e⟩))⟩)
    exact (Cond.const_iff _ _ (packed a b) (packed a b)).mpr
      ((Tile.last_iff (N m d) (pack (N m d) i j)).mpr (by rw [lo_pack a,hi_pack a]; exact ⟨r,s⟩))
end IK.Rank.Board
