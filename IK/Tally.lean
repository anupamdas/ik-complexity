import IK.Strict
/-! An injection from strict IPC steps to a finite list of tagged records.
Proposition A.1, with the adjunctions and signed interpolation explicit. -/
namespace IK.Types
open F Polarity Classical Status Profiles IPC
variable {α β : Type} {S H : List (F α)} {p c : F α}
  {M N : Model (F α)} {x : M.W} {y : N.W}
  {P : Pitts (F α)} {r s k : Nat}

def Heads (S H : List (F α)) := ∀ a ∈ S, Modal a → a ∈ H

def At (P : Pitts (F α)) (S : List (F α)) (k : Nat) (M : Model (F α)) (x : M.W) :=
  (∃ n, Covered M n) ∧ M.sat (E P true S k) x

theorem tally (P : Pitts (F α)) (L : Lyndon S) (heads : Heads S H) (k : Nat)
    (keys : F α → List β) (tag : F α → (M : Model (F α)) → M.W → β)
    (member : ∀ c ∈ H, ∀ (M : Model (F α)) (x : M.W), At P S k M x →
        ∀ r, Bad P S r M x c → tag c M x ∈ keys c)
    (inj : ∀ c ∈ H, ∀ (M N : Model (F α)) (x : M.W) (y : N.W), At P S k M x →
        At P S k N y → ∀ r s, Bad P S r M x c → Bad P S s N y c →
        tag c M x = tag c N y → Agree S M N x y) :
    ∃ r, k ≤ r ∧ r ≤ k + (H.map (fun c => (keys c).length)).sum ∧ Stable P S r := by
  let l := H.flatMap fun c => (keys c).map (Prod.mk c)
  have size : l.length = (H.map (fun c => (keys c).length)).sum := by simp [l,List.length_flatMap]
  rw [← size]
  apply start_or_lose P S k l (fun _ z => (z.head,tag z.head z.model z.point))
  · intro r hr z
    have m := heads z.head z.mem z.named
    have t := member _ m _ _ ⟨z.finite,earlier hr z.holds⟩ r z.fails
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,t,rfl⟩⟩
  · intro r s hr lt u v eq
    obtain ⟨M,x,a,na,ma,fm,hm,bm⟩ := u
    obtain ⟨N,y,b,_,_,fn,hn,bn⟩ := v
    change (a,tag a M x) = (b,tag b N y) at eq
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact conflict L lt ma bm bn hn (inj a (heads a ma na) M N x y
      ⟨fm,earlier hr hm⟩ ⟨fn,earlier (by omega) hn⟩ r s bm bn e)

def four : List Status := [yes,zero,dense,mixed]
theorem in_four (s : Status) : s ∈ four := by cases s <;> simp [four]

def shortKeys : F α → List (Mark ⊕ Status)
 | box _ => marks.map Sum.inl
 | dia _ => four.map Sum.inr
 | _ => []

noncomputable def shortTag (other : F α → F α) (c : F α) (M : Model (F α)) (x : M.W) :
    Mark ⊕ Status :=
  if pos c then .inl (record M x c (other c)) else .inr (state M x (other c))

def charge : F α → Nat
 | box _ => 10
 | dia _ => 4
 | _ => 0

theorem small_tally (P : Pitts (F α)) (L : Lyndon S) (heads : Heads S H)
    (other : F α → F α) (rest : ∀ c ∈ H, Rest S c (other c)) :
    ∃ r, r ≤ (H.map charge).sum ∧ Stable P S r := by
  have g : ∃ r, 0 ≤ r ∧ r ≤ 0 + (H.map (fun c => (shortKeys c).length)).sum ∧ Stable P S r := by
    apply tally P L heads 0 shortKeys (shortTag other)
    · intro c _ M x _ r b
      cases c with
      | box a => exact List.mem_map.mpr ⟨_,record_mem M x (box a) (other (box a)),rfl⟩
      | dia a => exact List.mem_map.mpr ⟨_,in_four (state M x (other (dia a))),rfl⟩
      | _ => contradiction
    · intro c m M N x y _ _ r s b t e
      cases c with
      | box a => exact two_names (rest _ m) b.1 t.1 (Sum.inl.inj e)
      | dia a => exact one_name (rest _ m) b.1 t.1 (Sum.inr.inj e)
      | _ => contradiction
  have eq : (fun c : F α => (shortKeys c).length) = charge := by
    funext c; cases c <;> rfl
  rw [eq,Nat.zero_add] at g
  obtain ⟨r,_,b,h⟩ := g
  exact ⟨r,b,h⟩

/-- With two names (or with padding), every choice of matrices has
a plateau by round twenty. -/
theorem twenty (P : Pitts (F α)) (L : Lyndon S) (heads : Heads S [c,p]) :
    ∃ r, r ≤ 20 ∧ Stable P S r := by
  let other := fun a => if a = c then p else c
  have rest : ∀ a ∈ [c,p], Rest S a (other a) := by
    intro a m b n h
    have k := heads b n h
    simp at m k
    unfold other
    split
    · next eq => rwa [eq]
    · next neq => rw [m.resolve_left neq]; exact k.symm
  obtain ⟨r,b,h⟩ := small_tally P L heads other rest
  have lo (x : F α) : charge x ≤ 10 := by cases x <;> simp [charge]
  exact ⟨r,Nat.le_trans b (by simp; have := lo c; have := lo p; omega),h⟩
end IK.Types
