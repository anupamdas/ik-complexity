import IK.Records
/-! Tagging a strict step with a head and a signed type. -/
namespace IK.Types
open F Polarity Classical Status Profiles IPC
variable {α β : Type} {S : List (F α)} {p c : F α}
  {M N : Model (F α)} {x : M.W} {y : N.W}
  {P : Pitts (F α)} {r s k : Nat}

def U (P : Pitts (F α)) (S : List (F α)) (r : Nat) (a : F α) :=
  P.univ (boxTest (gate true S (E P true S r)) a)
def V (P : Pitts (F α)) (S : List (F α)) (r : Nat) (a : F α) :=
  P.exis (diaTest (gate true S (E P true S r)) a)

theorem agree_U (P : Pitts (F α)) (L : Lyndon S) (r) {a} (m : box a ∈ S)
    (h : Agree S M N x y) : M.sat (U P S r a) x → N.sat (U P S r a) y := by
  have e := E_md P true S r
  have f := boxTest_md (gate_md true S e) a
  obtain ⟨c,sc,mc,g,j⟩ := L.positive _ _ a m e (P.umd _ f)
    ((P.adjU _ _ f (P.umd _ f)).mp (fun _ _ t => t))
  exact fun v => (P.adjU _ _ f mc).mpr j N y ((h sc).mp (g M x v))

theorem agree_V (P : Pitts (F α)) (L : Lyndon S) (r) {a} (m : dia a ∈ S)
    (h : Agree S M N x y) : N.sat (V P S r a) y → M.sat (V P S r a) x := by
  have e := E_md P true S r
  have f := diaTest_md (gate_md true S e) a
  obtain ⟨c,sc,mc,g,j⟩ := L.negative _ _ a m e (P.emd _ f)
    ((P.adjE _ _ f (P.emd _ f)).mp (fun _ _ t => t))
  exact fun v => g M x ((h sc).mpr ((P.adjE _ _ f mc).mpr j N y v))

theorem earlier (h : r ≤ s) (g : M.sat (E P true S s) x) :
    M.sat (E P true S r) x := by
  induction h with
  | refl => exact g
  | step _ ih => exact ih g.1

def Bad (P : Pitts (F α)) (S : List (F α)) (r : Nat) (M : Model (F α)) (x : M.W) :
    F α → Prop
 | .box a => Last M x (box a) ∧ M.sat (U P S r a) x
 | .dia a => M.V (dia a) x ∧ ¬M.sat (V P S r a) x
 | _ => False

structure Loss (P : Pitts (F α)) (S : List (F α)) (r : Nat) where
  model : Model (F α)
  point : model.W
  head : F α
  named : Modal head
  mem : head ∈ S
  finite : ∃ n, Covered model n
  holds : model.sat (E P true S r) point
  fails : Bad P S r model point head

def Stable (P : Pitts (F α)) (S : List (F α)) (r : Nat) :=
  Ent (E P true S r) (E P true S (r+1))

theorem loss (h : ¬Stable P S r) : Nonempty (Loss P S r) := by
  have bad : ¬Valid .k (impl (E P true S r) (E P true S (r+1))) :=
    fun v => h (fun M x => v M trivial x x (M.refl x))
  obtain ⟨M,fin,x,b⟩ := finite_model (fun _ u => u) (Nat.le_refl _) bad
  obtain ⟨y,_,g,no⟩ := fail_imp b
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
    obtain ⟨t,j,last⟩ := maximal fin w
    exact ⟨⟨M,t,box a,trivial,m,⟨_,fin⟩,M.persist _ (M.trans l j) g,
      last,M.persist (U P S r a) j u⟩⟩
  | dia a =>
    obtain ⟨z,l,u,w⟩ := fail_imp v
    exact ⟨⟨M,z,dia a,trivial,m,⟨_,fin⟩,M.persist _ l g,u,w⟩⟩
  | _ => exact False.elim (v M.always)

theorem conflict (L : Lyndon S) (lt : r < s) (m : c ∈ S) (h : Bad P S r M x c)
    (j : Bad P S s N y c) (u : N.sat (E P true S s) y) (a : Agree S M N x y) : False := by
  have q := E_get P true S (earlier (r:=r+1) lt u) m
  cases c with
  | box b => exact j.1.1 (q y (N.refl _) (agree_U P L r m a h.2))
  | dia b => exact h.2 (agree_V P L r m a (q y (N.refl _) j.1))
  | _ => contradiction

theorem start_or_lose (P : Pitts (F α)) (S : List (F α)) (k : Nat)
    (keys : List β) (tag : ∀ r, Loss P S r → β)
    (member : ∀ r, k ≤ r → ∀ e, tag r e ∈ keys)
    (new : ∀ r s, k ≤ r → r < s → ∀ e f, tag r e ≠ tag s f) :
    ∃ r, k ≤ r ∧ r ≤ k + keys.length ∧ Stable P S r := by
  apply byContradiction
  intro no
  have losses : ∀ i, ∃ t : Option β, ∀ h : i ≤ keys.length, ∃ e, t = some (tag (k+i) e) := by
    intro i
    by_cases q : i ≤ keys.length
    · obtain ⟨e⟩ := loss (show ¬Stable P S (k+i) from fun s => no ⟨k+i,by omega,by omega,s⟩)
      exact ⟨_,fun _ => ⟨e,rfl⟩⟩
    · exact ⟨none,fun u => False.elim (q u)⟩
  obtain ⟨f,w⟩ := Classical.skolem.mp losses
  let l := List.range (keys.length+1)
  have incl : l.map f ⊆ keys.map some := by
    intro a m
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,j⟩ := w i (Nat.le_of_lt_succ (List.mem_range.mp u))
    exact List.mem_map.mpr ⟨_,member _ (by omega) e,j.symm⟩
  have nodup : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j m n lt eq
    obtain ⟨a,u⟩ := w i (Nat.le_of_lt_succ (List.mem_range.mp m))
    obtain ⟨b,v⟩ := w j (Nat.le_of_lt_succ (List.mem_range.mp n))
    exact new (k+i) (k+j) (by omega) (by omega) a b (Option.some.inj (u.symm.trans (eq.trans v)))
  have g := Diagram.nodup_le nodup incl
  simp [l] at g
  omega
end IK.Types
