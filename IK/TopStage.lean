import IK.Combined
/-! Read back the source commitments. At a selected index all
outer value flags hold. Only unindexed challenges can disprove an
outer commitment. Each such challenge exposes every index. -/
namespace IK.Double
open Tile F Select IPC Carry
variable {m : Nat}
abbrev topM (m) := upper (combined m) m

theorem at_index {i j : Nat} {t : Point free (size m)} (a : i < size m) (b : j < size m) :
    indices (combined m) m (src (t,some j)) i ↔ j = i := by
  constructor
  · intro l
    exact Binary.bit_eq b a ((hasCode (m:=m) (i:=i) (j:=j) none t).mp (by
      rw [code,each_sat]
      exact fun k g => each_sat.mp l.2 k g))
  · rintro rfl
    exact ⟨⟨j,rfl,b⟩,each_sat.mpr (fun _ _ => rfl)⟩

theorem observed (p : OuterP m) (j : Nat) (v : Letter Unit) (i : Nat) (a : i < size m)
    (b : Bool) : (topM m).V (.bit i b) (src (leaf p (j,v),none)) ↔ j.testBit i = b := by
  unfold topM; rw [read_iff]
  constructor
  · intro g
    obtain ⟨k,e,t⟩ := g (src (leaf p (j,v),some i))
      ⟨(tree free (size m)).refl (leaf p (j,v)),.inl rfl⟩ ((at_index a a).mpr rfl)
    have h : i = k := Option.some.inj e
    subst k; exact t
  · rintro f (⟨y,_|k⟩|y) l u
    · obtain ⟨_,e,_⟩ := u.1; contradiction
    · obtain ⟨r,e,h⟩ := u.1
      have g : k = r := Option.some.inj e
      subst r
      have z := (at_index a h).mp u
      subst k
      exact ⟨i,rfl,(tree free (size m)).mono (p:=.bit i b) l.1 f⟩
    · exact False.elim l

theorem sample_eq (p : OuterP m) {i j : Nat} (a : i < size (size m))
    (b : j < size (size m)) (v : Letter Unit) :
    (topM m).sat (code (size m) i) (src (leaf p (j,v),none)) ↔ j = i := by
  rw [code,each_sat]
  exact ⟨fun f => Binary.bit_eq b a (fun k g => (observed p j v k g _).mp
    (f k (List.mem_range.mpr g))),fun e k g =>
      (observed p j v k (List.mem_range.mp g) _).mpr (by rw [e])⟩

theorem high_commit (p : OuterP m) (i : Nat) (a : i < size (size m)) (u : Bool) (t : Unit) :
    (topM m).sat ((board free (size m)).commit i u t) (src (highP p)) ↔ (i,u,t) ∈ p.h := by
  constructor
  · intro h
    apply (committed p a u t).mp
    rintro (_|⟨q,_|⟨j,v⟩⟩) e g
    · exact False.elim e
    · exact False.elim g.1
    have d := (code_read q a e.2.1 v).mp g.2
    exact (h (src (leaf q (j,v),none)) ⟨e,.inl rfl⟩
      ⟨trivial,(sample_eq q a e.2.1 v).mpr d⟩).resolve_right (fun k => k rfl)
  · rintro d (⟨y,_|k⟩|y) l g
    · rcases y with _|⟨q,_|⟨j,v⟩⟩
      · exact False.elim g.1
      · exact False.elim g.1
      have e : order (node p) (leaf q (j,v)) := l.1
      have z := (sample_eq q a e.2.1 v).mp g.2
      exact .inl ((committed p a u t).mpr d (leaf q (j,v)) e
        ⟨trivial,(code_read q a e.2.1 v).mpr z⟩)
    · exact Or.inr (by change some k ≠ none; simp)
    · exact False.elim l

def highStage (m) : Stage free (size m) (topM m) (basepoint m) where
  atP p := src (highP p)
  above _ := ⟨trivial,.inl rfl⟩
  mono _ _ e := ⟨e,.inl rfl⟩
  idle := id
  running _ := trivial
  live _ h := h.elim (fun f => f rfl) (fun f => f rfl)
  ended _ := Iff.rfl
  fresh := by
    rintro (x|x) e g
    · have a : x = origin m := Classical.byContradiction g
      subst x; rfl
    · exact False.elim e
  genuine := by
    rintro (⟨x,_|k⟩|x) e f g
    · rcases x with _|⟨p,_|l⟩
      · exact False.elim (g.elim id id)
      · exact ⟨p,rfl⟩
      · exact (f (.inl (by change some l ≠ none; simp))).elim
    · exact (f (.inr (by change some k ≠ none; simp))).elim
    · exact False.elim e
  record := high_commit

theorem available (m : Nat) (w : Nat) (a : w < size (size m)) :
    Acts (topM m) (basepoint m) m w := by
  have t := (highStage m).duties (trivial_win _)
  exact ⟨fun e => by rw [e]; exact t.1,t.2.1 _ a,t.2.2.1 _,fun e => by rw [e]; exact t.2.2.2.1⟩
end IK.Double
