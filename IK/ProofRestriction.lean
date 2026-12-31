import IK.ProofMatrices
/-! Local counting with a distinguished box fixed true. Keeping the
extra name in the stock lets us reuse the original edge formula. -/
namespace IK.Lifting
open F IPC Types Round Polarity Classical Profiles
variable {α : Type} {S : List (F α)} {p c b a : F α}
  {M N : Model (F α)} {x : M.W} {y : N.W}
  {P : Pitts (F α)} {r s : Nat}

def Three (S : List (F α)) (b c p : F α) :=
  ∀ a ∈ S, Modal a → a = b ∨ a = c ∨ a = p

theorem shrink {d t} (e : Three S b c p) (h : Signed S d t) :
    ∃ u, Signed [c,p] d u ∧ ∀ (M : Model (F α)) (x : M.W), M.V b x →
      (M.sat t x ↔ M.sat u x) := by
  induction h with
  | tt => exact ⟨_,.tt _,fun _ _ _ => Iff.rfl⟩
  | ff => exact ⟨_,.ff _,fun _ _ _ => Iff.rfl⟩
  | @bx a m =>
    rcases e _ m trivial with u|j
    · exact ⟨_,.tt _,fun M _ g => iff_of_true (u.symm ▸ g) M.always⟩
    · exact ⟨_,.bx (a:=a) (by simp [j]),fun _ _ _ => Iff.rfl⟩
  | @dm a m =>
    rcases e _ m trivial with u|j
    · exact ⟨_,.tt _,fun M _ g => iff_of_true (u.symm ▸ g) M.always⟩
    · exact ⟨_,.dm (a:=a) (by simp [j]),fun _ _ _ => Iff.rfl⟩
  | both _ _ i j | either _ _ i j | arrow _ _ i j =>
    obtain ⟨u,g,h⟩ := i
    obtain ⟨v,l,f⟩ := j
    first
    | exact ⟨_,.both g l,fun M x t => and_congr (h M x t) (f M x t)⟩
    | exact ⟨_,.either g l,fun M x t => or_congr (h M x t) (f M x t)⟩
    | refine ⟨_,.arrow g l,?_⟩
      intro M x t
      exact ⟨fun a y r w => (f M y (M.mono r t)).mp (a y r ((h M y (M.mono r t)).mpr w)),
        fun a y r w => (f M y (M.mono r t)).mpr (a y r ((h M y (M.mono r t)).mp w))⟩

theorem three_agree (e : Three S b c p) (v : M.V b x) (w : N.V b y)
    (u : Last M x c) (t : Last N y c) (q : record M x c p = record N y c p) :
    Agree S M N x y := by
  intro d a h
  obtain ⟨f,g,j⟩ := shrink e h
  have rest : Rest [c,p] c p := by simp [Rest]
  exact (j M x v).trans ((two_names rest u t q g).trans (j N y w).symm)

def Local (P : Pitts (F α)) (S : List (F α)) (b : F α) (r : Nat) :=
  ∀ M : Model (F α), ∀ x, M.V b x → M.sat (E P true S r) x → M.sat (E P true S (r+1)) x

def Boxes (S : List (F α)) := ∀ a, dia a ∉ S

theorem local_loss (bx : Boxes S) (h : ¬Local P S b r) :
    ∃ e : Loss P S r, e.model.V b e.point := by
  have bad : ¬Valid .k (impl (conj (atom b) (E P true S r)) (E P true S (r+1))) :=
    fun v => h (fun M x u t => v M trivial x x (M.refl x) ⟨u,t⟩)
  obtain ⟨M,fin,x,bad⟩ := finite_model (fun _ u => u) (Nat.le_refl _) bad
  obtain ⟨y,_,⟨j,g⟩,no⟩ := fail_imp bad
  have pick : ∃ a ∈ S, ¬M.sat (updateRule P (gate true S (E P true S r)) a) y := by
    apply byContradiction
    intro w
    refine no ⟨g,(meet_sat ..).mpr ?_⟩
    intro f m
    obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
    exact byContradiction fun e => w ⟨a,k,e⟩
  obtain ⟨a,m,v⟩ := pick
  cases a with
  | box a =>
    obtain ⟨z,l,u,w⟩ := fail_imp v
    obtain ⟨t,i,last⟩ := maximal fin w
    exact ⟨⟨M,t,box a,trivial,m,⟨_,fin⟩,M.persist _ (M.trans l i) g,
      last,M.persist (U P S r a) i u⟩,M.mono (M.trans l i) j⟩
  | dia a => exact (bx a m).elim
  | _ => exact False.elim (v M.always)

theorem lost_last (bx : Boxes S) (e : Loss P S r) : Last e.model e.point e.head := by
  have g := e.fails
  have m := e.mem
  cases q : e.head with
  | box a => rw [q] at g; exact g.1
  | dia a => rw [q] at m; exact (bx _ m).elim
  | _ => rw [q] at g; contradiction

theorem local_early (P : Pitts (F α)) (bx : Boxes S) (three : Three S b c p) :
    ∃ r, r ≤ 20 ∧ Local P S b r := by
  apply byContradiction
  intro n
  let R (i) (e : Loss P S i) := e.model.V b e.point
  have losses : ∀ i : Fin 21, ∃ e, R i.val e :=
    fun i => local_loss bx (fun h => n ⟨_,by omega,h⟩)
  obtain ⟨e,j⟩ := Classical.skolem.mp losses
  have cases' (i : Fin 21) : (e i).head = c ∨ (e i).head = p := by
    have d := three _ (e i).mem (e i).named
    exact d.resolve_left (fun g => (lost_last bx (e i)).1 (g.symm ▸ j i))
  let tag (i : Fin 21) := if (e i).head = c then
      (true,record (e i).model (e i).point c p)
    else (false,record (e i).model (e i).point p c)
  let keys := marks.map (Prod.mk true) ++ marks.map (Prod.mk false)
  let l := List.finRange 21
  have sub : l.map tag ⊆ keys := by
    intro a m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    unfold tag
    split
    · exact List.mem_append_left _ (List.mem_map_of_mem (record_mem ..))
    · exact List.mem_append_right _ (List.mem_map_of_mem (record_mem ..))
  have distinct (i k : Fin 21) (w : i < k) (v : tag i = tag k) : False := by
    have h := (cases' i)
    have g := (cases' k)
    have r := lost_last bx (e i)
    have t := lost_last bx (e k)
    have cf := conflict (Polarity.lyndon S) (P:=P) (show i.val < k.val from w)
      (e i).mem (e i).fails (N:=(e k).model) (y:=(e k).point)
    simp only [tag] at v
    split at v <;> split at v
    · next a b =>
      rw [a] at r; rw [b] at t
      apply cf (by rw [a,← b]; exact (e k).fails) (e k).holds
      exact three_agree three (j i) (j k) r t (Prod.mk.inj v).2
    · simp at v
    · simp at v
    · next a b =>
      have u := h.resolve_left a
      have z := g.resolve_left b
      rw [u] at r; rw [z] at t
      apply cf (by rw [u,← z]; exact (e k).fails) (e k).holds
      exact three_agree (fun a m q => (three a m q).imp_right Or.symm) (j i) (j k) r t (Prod.mk.inj v).2
  have nodup : (l.map tag).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {_ _} _ _ w => distinct _ _ w)
      (show (List.finRange 21).Pairwise (· < ·) from by decide)
  have g := Diagram.nodup_le nodup sub
  simp [l,keys,marks] at g

end IK.Lifting
