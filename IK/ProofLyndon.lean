import IK.ProofSigned
/-! Proof of the signed interpolation instances used in the paper.
The theorem supplies Lyndon for every finite stock. -/
namespace IK.Polarity
open F Round IPC
variable {α β : Type} {S : List (F α)}

theorem component {t : Theory β} (p : Realized t) {l : List (F β)}
    (e : t (meet l)) {a} (h : a ∈ l) : t a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact p.fst (a:=a) (b:=meet l) e
    · exact ih (p.snd (a:=b) (b:=meet l) e) u

theorem pair_sound (z : Point S) (e : z.y (pairs true S)) : (combined S).sat (pairs true S) z := by
  apply (meet_sat ..).mpr
  intro b g
  have t := component z.q e g
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp g
  cases a with
  | box a =>
    intro v l h
    have d := v.path.pos (.bx m) h
    have k : v.y (conj (rightF (sharp a)) (rightF (atom (box a)))) := v.q.mp (l.2 _ t) d
    exact ⟨(truthR v (md_sharp a)).mpr (v.q.fst k),v.q.snd k⟩
  | dia a =>
    intro v l h
    have d : v.y (disj (rightF (sharp a)) (rightF (atom (dia a)))) := by
      rcases h with h|h
      · exact v.q.left ((truthR v (md_sharp a)).mp h)
      · exact v.q.right h
    exact v.path.neg (.dm m) (v.q.mp (l.2 _ t) d)
  | _ => exact (combined S).always

theorem gate_sound (z : Point S) {e} (m : e.md = 0) (t : z.y (gate true S e)) :
    (combined S).sat (gate true S e) z :=
  ⟨pair_sound z (z.q.fst t),(truthR z m).mpr (z.q.snd t)⟩

theorem box_sound (z : Point S) {e} (m : e.md = 0) {a}
    (t : (combined S).sat (boxTest (gate true S e) a) z) :
    z.y (boxTest (gate true S e) a) := by
  apply z.q.curry
  apply Classical.byContradiction
  intro f
  obtain ⟨T,p,g,h⟩ := counterpoint f
  obtain ⟨v,r,l⟩ := liftR z p (fun _ m => g _ (.inr m))
  rw [← l] at g h
  exact h ((truthR v (md_sharp a)).mp (t v r (gate_sound v m (g _ (.inl rfl)))))

theorem dia_sound (z : Point S) {e} (m : e.md = 0) {a}
    (t : z.y (diaTest (gate true S e) a)) :
    (combined S).sat (diaTest (gate true S e) a) z :=
  ⟨gate_sound z m (z.q.fst t),(truthR z (md_sharp a)).mpr (z.q.snd t)⟩

theorem positive (e d : F (F α)) (a : F α) (m : e.md = 0) (n : d.md = 0)
    (h : ∀ M : Model (Both α), ∀ x, (X M).sat d x → M.sat (boxTest (gate true S e) a) x) :
    ∃ c, Signed S true c ∧ c.md = 0 ∧ Ent d c ∧
      ∀ M : Model (Both α), ∀ x, (X M).sat c x → M.sat (boxTest (gate true S e) a) x := by
  let T := boxTest (gate true S e) a
  let B : R α := fun b => ∃ c, Signed S true c ∧ Ent d c ∧ b = leftF c
  have z : B top := ⟨top,.tt _,fun M _ _ => M.always,rfl⟩
  have j {u v} (g : B u) (k : B v) : B (conj u v) := by
    obtain ⟨_,i,l,rfl⟩ := g
    obtain ⟨_,t,f,rfl⟩ := k
    exact ⟨_,.both i t,fun M x b => ⟨l M x b,f M x b⟩,rfl⟩
  suffices Entails (unionT (fun _ => False) B) T by
    obtain ⟨_,⟨c,p,q,rfl⟩,g⟩ := compress z j this
    exact ⟨c,p,depth p,q,fun M x t => singleton_ent g M x ((rename_sat M Sum.inl _ _).mpr t)⟩
  apply Classical.byContradiction
  intro f
  obtain ⟨y,q,g,b⟩ := counterpoint f
  have s : Compatible (singletonT d) (NoPosL S y) := by
    rintro u ⟨p,t⟩ r
    exact t (g _ (.inr ⟨u,p,singleton_ent r,rfl⟩))
  obtain ⟨x,p,i,t⟩ := supplyL q _ s
  obtain ⟨x',p',u,k⟩ := extendL p q t
  let w : Point S := ⟨x',y,p',q,k⟩
  exact b (box_sound w m (h (combined S) w ((truthL w n).mpr (u _ (i _ (.inl rfl))))))

theorem negative (e d : F (F α)) (a : F α) (m : e.md = 0) (n : d.md = 0)
    (h : ∀ M : Model (Both α), ∀ x, M.sat (diaTest (gate true S e) a) x → (X M).sat d x) :
    ∃ c, Signed S false c ∧ c.md = 0 ∧ Ent c d ∧
      ∀ M : Model (Both α), ∀ x, M.sat (diaTest (gate true S e) a) x → (X M).sat c x := by
  let T := diaTest (gate true S e) a
  let B : L α := fun c => Signed S false c ∧ Ent T (leftF c)
  have z : B top := ⟨.tt _,fun M _ _ => M.always⟩
  have j {u v} (g : B u) (k : B v) : B (conj u v) :=
    ⟨.both g.1 k.1,fun M x b => ⟨g.2 M x b,k.2 M x b⟩⟩
  suffices Entails (unionT (fun _ => False) B) d by
    obtain ⟨c,⟨p,q⟩,g⟩ := compress z j this
    exact ⟨c,p,depth p,singleton_ent g,fun M x t => (rename_sat M Sum.inl _ _).mp (q M x t)⟩
  apply Classical.byContradiction
  intro f
  obtain ⟨x,p,i,b⟩ := counterpoint f
  have s : Compatible (singletonT T) (NoNegR S x) := by
    rintro _ ⟨u,k,t,rfl⟩ r
    exact t (i _ (.inr ⟨k,singleton_ent r⟩))
  obtain ⟨y,q,g,t⟩ := supplyR p _ s
  obtain ⟨y',q',u,k⟩ := extendR p q t
  let w : Point S := ⟨x,y',p,q',k⟩
  exact b ((truthL w n).mp (h (combined S) w (dia_sound w m (u _ (g _ (.inl rfl))))))

theorem lyndon (S : List (F α)) : Lyndon S :=
  ⟨fun e d a _ => positive e d a,fun e d a _ => negative e d a⟩

end IK.Polarity
