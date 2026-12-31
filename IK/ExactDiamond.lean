import IK.ExactRead
/-! Back propagation of names. A virtual demand at a spent checker
has a direct witness at each paid predecessor. -/
namespace IK.Exact.Witness
open F Select Round World
variable {n i : Nat} {p q : Place} {a b : C n i} {x y z : World n}

theorem Entry.offers (e : Entry n i p a) :
    a.h = phase i ∨ wild i p a.h := e.elim (fun v => .inr v.1) (fun v => .inl v.1)

theorem ready : (plain n).sat (arg n .alive) (mac i p) := by
  refine ⟨trivial,?_⟩
  intro y l g
  cases l with | @mac _ _ q l =>
    change q.mode = 2 ∨ 0 < q.len
    apply Classical.byContradiction; intro e
    have m : q.mode ≤ 1 := by omega
    let r : Place := ⟨1,q.len,q.word⟩
    have u : Rise q r := ⟨m,.inl (by omega),by exact Nat.le_refl _,fun _ _ => rfl⟩
    have t : r.mode = 2 ∨ 0 < r.len := g (mac i r) (Le.mac _ u) (by exact Fin.le_refl _)
    simp [r] at t; omega

theorem ghost_pass (e : Edge x y) {u} (g : ghost y u) : listed x u := by
  cases e with
  | loop => exact .inr g
  | @next i p q _ t =>
    rcases g with ⟨rfl,⟨_,v⟩⟩|⟨h,k,w,rfl,_,a,l⟩
    · have h : p.mode = 2 := by have := t.2.2; omega
      exact .inl ⟨_,Edge.loop h,ready⟩
    · apply mac_choice _ _ l; right
      rcases t.2.2 with z|⟨z,_⟩
      · exact .inl z
      · exact .inr ⟨z,by rw [a,phase]; simp⟩
  | start t =>
    rcases g with ⟨_,v⟩|⟨h,k,w,rfl,_,_,rfl,_,l⟩
    · exact False.elim v
    · exact mac_choice _ _ l t.offers
  | step t =>
    rcases g with ⟨_,v⟩|⟨h,k,w,rfl,_,_,rfl,u,l⟩
    · exact False.elim v
    · rw [←t.2.2.1]
      exact chk_choice _ _ l (Nat.lt_trans t.2.1 u)

theorem spent {j r} (t : p.mode = 2) {d}
    (u : (plain n).sat (arg n d) (mac j r)) :
    listed (mac (n:=n) i p) (arg n d) := by
  refine .inl ⟨_,Edge.loop t,?_⟩
  cases d with
  | alive => exact ready
  | escape | phase | letter => exact ⟨trivial,.inl t⟩
  | incoming => exact ⟨trivial,by show p.mode ≠ 0; omega⟩
  | choose | read => exact False.elim u.1

theorem reach (hn : 0 < n) (e : Edge x y) (f : Edge y z) {d}
    (u : (plain n).sat (arg n d) z) : listed x (arg n d) := by
  cases e with
  | loop => exact .inl ⟨_,f,u⟩
  | @next i p q _ t =>
    cases f with
    | next _ r =>
      apply spent _ u
      have := t.2.2; have := r.2.2; omega
    | loop v =>
      apply spent _ u; have := t.2.2; omega
    | @start _ _ a g =>
      cases d with
      | choose h k v =>
        have w : h = a.h ∧ k = a.j := u.1
        exact mac_choice _ _ (w.2.symm ▸ a.lt) (.inr (t.wild g w.1))
      | read => exact t.copy hn g u
      | alive => exact False.elim u.1
      | _ => exact False.elim u.1
  | @start i p a t =>
    cases f with
    | @step _ _ _ b s =>
      cases d with
      | choose h k v =>
        have w : h = a.h ∧ k = b.j := ⟨u.1.1.trans s.2.2.1.symm,u.1.2⟩
        rw [w.1,w.2]; exact mac_choice _ _ b.lt t.offers
      | read =>
        obtain ⟨r,_,g,_⟩ := (read_spec hn).mp u
        exact .inl ⟨_,Edge.start (t.full s g r.2.symm),u⟩
      | alive => exact False.elim u.1
      | _ => exact False.elim u.1
  | @step i p a b t =>
    cases f with
    | @step _ _ _ c s =>
      cases d with
      | choose h k v =>
        have w : h = a.h ∧ k = c.j := ⟨u.1.1.trans (t.2.2.1.trans s.2.2.1).symm,u.1.2⟩
        rw [w.1,w.2]; exact chk_choice _ _ c.lt (Nat.lt_trans t.2.1 s.2.1)
      | read =>
        obtain ⟨r,_,g,_⟩ := (read_spec hn).mp u
        exact .inl ⟨_,Edge.step (t.compose s g r.2.symm),u⟩
      | alive => exact False.elim u.1
      | _ => exact False.elim u.1

theorem diamonds (hn : 0 < n) (e : Edge x y) {d}
    (h : (model n).sat (sharp (arg n d)) y ∨ listed y (arg n d)) : listed x (arg n d) := by
  rcases h with h|⟨z,f,u⟩|g
  · exact .inl ⟨_,e,(sharp_arg ..).mp h⟩
  · exact reach hn e f u
  · exact ghost_pass e g

theorem present (r : paid x 1) {d} (h : listed x (arg n d)) :
    ∃ y, Budget.keep (plan n) x y ∧ (model n).sat (sharp (arg n d)) y := by
  rcases h with ⟨y,e,v⟩|g
  · exact ⟨_,keep e r,(sharp_arg ..).mpr v⟩
  · exact (no_ghost r g).elim
end IK.Exact.Witness
