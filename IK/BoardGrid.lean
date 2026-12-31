import IK.BoardInverse
/-! A second payload reads a spare coordinate. A live sample can carry
a cell code only if both coordinates are fixed. -/
namespace IK.Rank.Board
open Tile F Select IPC Carry Grid
variable {γ : Type} [DecidableEq γ] {m d n i j r : Nat} {x : W}

def vary (m d : Nat) : A → W → Prop
 | .pub (.pay r b), x =>
    if r = d+1 then ∃ w, x (d+2) = some w ∧ ∃ i, x d = some i ∧ w.testBit i = b
    else Grid.valn m (.pub (.pay r b)) x
 | a,x => Grid.valn m a x

def space (m d : Nat) : Model A :=
  {grid m with
   V := vary m d
   mono := by
    intro a x y t f
    have base (p : A) : Grid.valn m p x → Grid.valn m p y := (grid m).mono (p:=p) t
    cases a with
    | mark p => exact base (.mark p) f
    | old a => exact base (.old a) f
    | pub p =>
      cases p with
      | slot r => exact base (.pub (.slot r)) f
      | bit k b => exact base (.pub (.bit k b)) f
      | dead r => exact base (.pub (.dead r)) f
      | pay r b =>
        rw [vary] at f ⊢
        split <;> rename_i h <;> simp only [h, if_true, if_false] at f
        · obtain ⟨w,e,i,g,l⟩ := f; exact ⟨w,t _ _ e,i,t _ _ g,l⟩
        · exact base (.pub (.pay r b)) f}

theorem same (h : r ≤ d+1) (i) :
    (space m d).sat (addr m r i) x ↔ (grid m).sat (addr m r i) x := by
  induction r generalizing i x with
  | zero =>
    rw [addr,each_sat,each_sat]; exact Iff.rfl
  | succ r ih =>
    rw [addr_iff,addr_iff]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    rw [on_iff,on_iff]
    refine forall_congr' fun y => forall_congr' fun _ => forall_congr' fun _ => ?_
    rw [ih (by omega)]
    change (_ → vary m d (.pub (.pay r _)) y) ↔ _
    rw [vary,if_neg (by omega)]
    exact Iff.rfl

theorem ok (m d) : Good (space m d) orig m (d+1) start := by
  have g := regular m (d+1)
  constructor
  · exact g.fresh
  · intro r a y e b
    obtain ⟨i,j,t⟩ := g.total r a y e b
    exact ⟨i,j,(same a i).mpr t⟩
  · intro r a i b
    obtain ⟨y,e,t,v⟩ := g.dense r a i b
    exact ⟨y,e,t,(same a i).mpr v⟩
  · intro r a y e t i b j c v w
    exact g.single r a y e t i b j c ((same a i).mp v) ((same a j).mp w)

theorem second (h : Live (space m d) (d+1) x) :
    (space m d).sat (coord m d (d+1) j) x ↔
      ∃ w, x (d+2) = some w ∧ ∀ k, k < N m d → w.testBit k = j.testBit k := by
  rw [coord_iff]
  have pay (y : W) (u : Bool) : (space m d).sat (P (d+1) u) y ↔
      ∃ w, y (d+2) = some w ∧ ∃ i, y d = some i ∧ w.testBit i = u := by
    change vary m d (.pub (.pay (d+1) u)) y ↔ _
    rw [vary,if_pos rfl]
  constructor
  · intro g
    have readout (k) (a : k < N m d) : ∃ w, x (d+2) = some w ∧ w.testBit k = j.testBit k := by
      obtain ⟨l,r⟩ := Grid.choose (m:=m) (d:=d) (x:=x) h.2 a
      have v : put x d k d = some k := by simp [put]
      have z := (same (Nat.le_succ d) _).mpr ((agrees r a).mpr v)
      obtain ⟨w,e,i,f,q⟩ := (pay ..).mp (on_iff.mp (g _ a) _ l r z)
      have eq := Option.some.inj (v.symm.trans f)
      exact ⟨w,by simpa [put] using e,by rwa [← eq] at q⟩
    obtain ⟨w,e,_⟩ := readout 0 (positive m d)
    refine ⟨w,e,fun k a => ?_⟩
    obtain ⟨v,f,q⟩ := readout k a
    rwa [Option.some.inj (e.symm.trans f)]
  · rintro ⟨w,e,g⟩ k a
    exact on_iff.mpr fun y l v f => (pay ..).mpr
      ⟨w,l _ _ e,k,(agrees v a).mp ((same (Nat.le_succ d) _).mp f),g k a⟩

variable (B : Square γ)
abbrev dim (m d : Nat) := N m d+N m d
abbrev sample (B : Square γ) (m d : Nat) (i : Nat) (x : W) :=
  (U B m d (space m d)).sat (code (dim m d) i) x

theorem readAt (h : Live (space m d) (d+1) x) (t : i < size (dim m d)) :
    sample B m d i x ↔ x (d+1) = some (lo (N m d) i) ∧
      ∃ w, x (d+2) = some w ∧ ∀ k, k < N m d → w.testBit k = (hi (N m d) i).testBit k := by
  obtain ⟨a,_⟩ := halves t
  have v := decode (M:=space m d) (x:=x) B a (hi (N m d) i)
  rw [unpack,second h] at v
  exact v.trans (and_congr ((same (m:=m) (Nat.le_refl (d+1)) _).trans
    (agrees (m:=m) (d:=d+1) (x:=x) h a)) Iff.rfl)

theorem dense (a : i < size (dim m d)) :
    ∃ x, Grid.le orig x ∧ Live (space m d) (d+1) x ∧ sample B m d i x := by
  let u := lo (N m d) i
  let v := hi (N m d) i
  let y := put (put orig (d+1) u) (d+2) v
  have l : y (d+1) = some u := by simp [y,put]
  have r : y (d+2) = some v := by simp [y,put]
  have g : Live (space m d) (d+1) y := by
    refine ⟨⟨u,l,(halves a).1⟩,?_⟩
    rintro ⟨k,b,w,z⟩
    simp [y,put,show k ≠ d+2 by omega,show k ≠ d+1 by omega,orig] at z
  exact ⟨y,fun _ _ h => Option.noConfusion h,g,(readAt B g a).mpr ⟨l,v,r,fun _ _ => rfl⟩⟩

theorem single (h : Live (space m d) (d+1) x) (a : i < size (dim m d)) (b : j < size (dim m d))
    (p : sample B m d i x) (q : sample B m d j x) : i = j := by
  obtain ⟨e,u,f,g⟩ := (readAt B h a).mp p
  obtain ⟨e',v,f',g'⟩ := (readAt B h b).mp q
  have eq := Option.some.inj (f.symm.trans f')
  subst v
  have l := Option.some.inj (e.symm.trans e')
  have r := Binary.bit_eq (n:=N m d) (halves a).2 (halves b).2
    (fun k a => (g k a).symm.trans (g' k a))
  have z := unpack (N m d) i
  rwa [l,r,unpack,eq_comm] at z
end IK.Rank.Board
