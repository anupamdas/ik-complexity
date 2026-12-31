import IK.Ultra
import IK.Definitions
import IK.Generation
/-! Realised IPC theories. Extension and exact projection by compactness. -/
namespace IK.IPC
open F
variable {α β ι : Type}
abbrev Theory (α : Type) := F α → Prop
def tp (M : Model α) (x : M.W) : Theory α := fun a => a.md = 0 ∧ M.sat a x
def Real (t : Theory α) := ∃ M : Model α, ∃ x, tp M x = t
def Ext (s t : Theory α) := ∀ a, s a → t a
theorem ext_self (s : Theory α) : Ext s s := fun _ h => h
theorem ext_trans {t s u : Theory α} (e : Ext s t) (f : Ext t u) : Ext s u :=
  fun a h => f a (e a h)
theorem goes {M : Model α} {x y : M.W} (l : M.le x y) : Ext (tp M x) (tp M y) :=
  fun a h => ⟨h.1,M.persist a l h.2⟩
theorem Real.pure {t : Theory α} (r : Real t) {a} (h : t a) : a.md = 0 := by
  obtain ⟨M,x,rfl⟩ := r
  exact h.1

def view (M : Model β) (f : α → β) : Model α :=
  {M with V := fun p => M.V (f p),mono := fun h => M.mono h}
@[simp] theorem md_rename (a : F α) (f : α → β) : (a.rename f).md = a.md := by
  induction a <;> simp [F.rename,F.md, *]
theorem rename_sat (M : Model β) (f : α → β) (a : F α) (x : M.W) :
    M.sat (a.rename f) x ↔ (view M f).sat a x := by
  induction a generalizing x with
  | atom _ | bot => exact Iff.rfl
  | conj a b i j => exact and_congr (i x) (j x)
  | disj a b i j => exact or_congr (i x) (j x)
  | impl a b i j => exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i y) (j y))
  | box a i => exact forall_congr' fun _ => imp_congr Iff.rfl (forall_congr' fun z => imp_congr Iff.rfl (i z))
  | dia a i => exact exists_congr fun y => and_congr Iff.rfl (i y)

theorem compactSigns (A : ι → F α) (B : ι → Prop)
    (sat : ∀ l : List ι, ∃ M : Model α, ∃ x, ∀ i ∈ l, (M.sat (A i) x ↔ B i)) :
    ∃ M : Model α, ∃ x, ∀ i, (M.sat (A i) x ↔ B i) := by
  obtain ⟨U,h⟩ := Ultra.fine ι
  obtain ⟨M,g⟩ := Classical.skolem.mp sat
  obtain ⟨x,p⟩ := Classical.skolem.mp g
  refine ⟨U.product M,x,?_⟩
  intro i
  rw [U.los]
  constructor
  · intro e
    apply Classical.byContradiction
    exact fun k => U.conflict (h i) e (fun l m t => k ((p l i m).mp t))
  · exact fun b => U.up (h i) (fun l m => (p l i m).mpr b)

abbrev Pure (α : Type) := {a : F α // a.md = 0}

theorem finite_test {t : Theory α} (r : Real t) (l : List (Pure α)) :
    ∃ D C : F α, D.md = 0 ∧ C.md = 0 ∧ t D ∧ ¬t C ∧
      ∀ M : Model α, ∀ x, M.sat D x → ¬M.sat C x →
        ∀ a ∈ l, (M.sat a.val x ↔ t a.val) := by
  obtain ⟨N,y,rfl⟩ := r
  induction l with
  | nil => exact ⟨top,bot,rfl,rfl,⟨rfl,N.always⟩,fun h => h.2,by simp⟩
  | cons a l ih =>
    obtain ⟨d,c,md,mc,p,q,v⟩ := ih
    by_cases h : N.sat a.val y
    · refine ⟨conj a.val d,c,by simp [F.md,md,a.property],mc,
        ⟨by simp [F.md,md,a.property],h,p.2⟩,q,?_⟩
      intro M x k j b m
      rcases List.mem_cons.mp m with rfl|e
      · exact iff_of_true k.1 ⟨b.property,h⟩
      · exact v M x k.2 j b e
    · have z : ¬ N.sat c y := fun hc => q ⟨mc,hc⟩
      refine ⟨d,disj a.val c,md,by simp [F.md,mc,a.property],p,
        fun u => Or.elim u.2 h z,?_⟩
      intro M x k j b m
      rcases List.mem_cons.mp m with rfl|e
      · exact iff_of_false (fun g => j (.inl g)) (fun g => h g.2)
      · exact v M x k (fun g => j (.inr g)) b e

/-- Pin down the entire projected theory, subject to signed side conditions.
A single positive and single negative formula suffice in each finite test. -/
theorem pin {t : Theory α} (r : Real t) (f : α → β) (A : ι → F β) (B : ι → Prop)
    (h : ∀ D C, md D = 0 → md C = 0 → t D → ¬t C →
      ∃ M : Model β, ∃ u, (view M f).sat D u ∧ ¬(view M f).sat C u ∧
        ∀ i, (M.sat (A i) u ↔ B i)) :
    ∃ M : Model β, ∃ u, tp (view M f) u = t ∧ ∀ i, (M.sat (A i) u ↔ B i) := by
  let a := Sum.elim (fun p : Pure α => p.val.rename f) A
  let b := Sum.elim (fun p : Pure α => t p.val) B
  have g : ∀ l : List (Pure α ⊕ ι), ∃ M : Model β, ∃ u, ∀ i ∈ l, (M.sat (a i) u ↔ b i) := by
    intro l
    let pick := Sum.elim (fun x : Pure α => x) (fun _ : ι => (⟨top,rfl⟩ : Pure α))
    obtain ⟨d,c,md,mc,p,q,v⟩ := finite_test r (l.map pick)
    obtain ⟨M,u,hd,hc,k⟩ := h d c md mc p q
    refine ⟨M,u,?_⟩
    rintro (i|i) m
    · exact (rename_sat M f i.val u).trans (v (view M f) u hd hc i (List.mem_map_of_mem (f:=pick) m))
    · exact k i
  obtain ⟨M,u,k⟩ := compactSigns a b g
  refine ⟨M,u,?_,fun i => k (.inr i)⟩
  funext p
  apply propext
  by_cases e : p.md = 0
  · have eq := (rename_sat M f p u).symm.trans (k (.inl ⟨p,e⟩))
    exact (and_iff_right e).trans eq
  · exact iff_of_false (fun v => e v.1) (fun v => e (r.pure v))

/-- Extension of joint prime types with an exactly prescribed projection. -/
theorem project (M : Model β) (f : α → β) (x : M.W) {t : Theory α}
    (r : Real t) (e : Ext (tp (view M f) x) t) :
    ∃ N : Model β, ∃ y, tp (view N f) y = t ∧ Ext (tp M x) (tp N y) := by
  let A := fun p : {a // tp M x a} => p.val
  have p := pin r f A (fun _ => True)
  have g : ∃ N : Model β, ∃ y, tp (view N f) y = t ∧ ∀ i, (N.sat (A i) y ↔ True) := by
    apply p
    intro d c md mc u v
    have n : ¬ (view M f).sat (impl d c) x := by
      intro w
      have z := e (impl d c) ⟨by simp [F.md,md,mc],w⟩
      obtain ⟨P,i,rfl⟩ := r
      exact v ⟨mc,z.2 i (P.refl i) u.2⟩
    obtain ⟨y,l,k,h⟩ := fail_imp n
    exact ⟨M,y,k,h,fun i => iff_of_true (M.persist _ l i.property.2) trivial⟩
  obtain ⟨N,y,z,u⟩ := g
  exact ⟨N,y,z,fun a h => ⟨h.1,(u ⟨a,h⟩).mpr trivial⟩⟩

theorem project_ext {M N : Model β} {x : M.W} {y : N.W}
    (e : Ext (tp M x) (tp N y)) (f : α → β) :
    Ext (tp (view M f) x) (tp (view N f) y) := by
  intro a h
  have z := e (a.rename f) ⟨by simp [h.1],(rename_sat M f a x).mpr h.2⟩
  exact ⟨h.1,(rename_sat N f a y).mp z.2⟩
end IK.IPC
