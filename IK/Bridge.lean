import IK.Outer
import IK.Unrolling
/-! A linear list of copied variables suffices for the external
alphabet, including all of its exponentially many bit tests. -/
namespace IK.Double
open Tile F Select IPC Carry
variable {K : Model A} {m w : Nat} {x y : K.W} {α : Type}

def shared (m : Nat) : List A :=
  [A.high .start,.high .active,.high .spent,.high .done,.high .sample,
   .high (.val false ()),.high (.val true ()),.payload false,.payload true,.low (.data .sample)] ++
  (List.range m).map (fun i => A.low (.data (.bit i false))) ++
  (List.range m).map (fun i => A.low (.data (.bit i true)))

def sync (p : A) := conj (impl (atom p) (box (atom p))) (impl (dia (atom p)) (atom p))
def copies (m : Nat) := each (shared m) sync

theorem sync_iff : K.sat (copies m) x ↔
    ∀ u, K.le x u → ∀ v, K.R u v → ∀ p ∈ shared m, K.V p u ↔ K.V p v := by
  constructor
  · intro h u e v r p a
    have d := each_sat.mp h p a
    exact ⟨fun g => d.1 u e g u (K.refl _) v r,fun g => d.2 u e ⟨v,r,g⟩⟩
  · intro h
    apply each_sat.mpr
    intro p a
    refine ⟨fun u l t z q v r => (h z (K.trans l q) v r p a).mp (K.mono q t),?_⟩
    rintro u l ⟨v,r,b⟩
    exact (h u l v r p a).mpr b

theorem shared_index (t : K.sat (copies m) x) (r : K.R x y) (i : Nat) :
    indices K m x i ↔ indices K m y i := by
  have p := sync_iff.mp t x (K.refl _) y r
  apply and_congr (p (.low (.data .sample)) (by simp [shared]))
  rw [code,each_sat,each_sat]
  refine forall_congr' fun k => imp_congr_ctx Iff.rfl fun u =>
    p (.low (.data (.bit k (i.testBit k)))) ?_
  cases i.testBit k <;> simp [shared,List.mem_range.mp u]

theorem shared_value (t : K.sat (copies m) x) (r : K.R x y) (q : Flag Unit) :
    (upper K m).V q x ↔ (upper K m).V q y := by
  have p := sync_iff.mp t
  cases q with
  | bit i b =>
    rw [read_iff,read_iff]
    have a : A.payload b ∈ shared m := by cases b <;> simp [shared]
    constructor
    · intro h v e u
      obtain ⟨z,j,l⟩ := K.back r e
      exact (p z l v j _ a).mp (h z l ((shared_index (K.persist _ l t) j i).mpr u))
    · intro h z l u
      obtain ⟨v,j,e⟩ := K.forth r l
      exact (p z l v j _ a).mpr (h v e ((shared_index (K.persist _ l t) j i).mp u))
  | val u v =>
    exact p _ (K.refl _) _ r (.high (.val u v)) (by cases u <;> cases v <;> simp [shared])
  | _ => exact p _ (K.refl _) _ r (.high _) (by simp [shared])

def Agree (M : Model α) (x : M.W) (N : Model α) (y : N.W) :=
  ∀ a, a.md = 0 → (M.sat a x ↔ N.sat a y)

theorem agree (M N : Model α) (S : M.W → N.W → Prop)
    (forth : ∀ {x y u}, S x y → M.le x u → ∃ v, S u v ∧ N.le y v)
    (back : ∀ {x y v}, S x y → N.le y v → ∃ u, S u v ∧ M.le x u)
    (atom_eq : ∀ {x y}, S x y → ∀ p, M.V p x ↔ N.V p y)
    {x y} (s : S x y) : Agree M x N y := by
  intro a z
  have e := ipc_transfer M N S id forth back atom_eq a z s
  simpa only [rename_id] using e

theorem along (t : K.sat (copies m) x) (r : K.R x y) :
    Agree (upper K m) x (upper K m) y := by
  apply agree (upper K m) (upper K m) (fun u v => K.le x u ∧ K.R u v) _ _ _ ⟨K.refl x,r⟩
  · rintro a b c ⟨e,g⟩ l
    obtain ⟨v,h,j⟩ := K.forth g l
    exact ⟨v,⟨K.trans e l,h⟩,j⟩
  · rintro a b c ⟨e,g⟩ l
    obtain ⟨v,h,j⟩ := K.back g l
    exact ⟨v,⟨K.trans e j,h⟩,j⟩
  · exact fun h => shared_value (K.persist _ h.1 t) h.2

theorem pure_code (m i) : (@code Unit m i).md = 0 :=
  (Cost.allOf (List.range m) (fun k _ => Cost.lit (Flag.bit (γ:=Unit) k (i.testBit k)))).1

namespace Acts
variable {M N : Model (Flag Unit)} {u : M.W} {v : N.W}
theorem pass (e : ∀ a, a.md = 0 → M.sat a u → N.sat a v) (t : Acts M u m w) :
    Acts N v m w := by
  refine ⟨fun z => e _ ?_ (t.1 z),e _ ?_ t.2.1,fun z => e _ ?_ (t.2.2.1 z),
    fun z => e _ ?_ (t.2.2.2 z)⟩
  all_goals simp [two,excl,board,play,free,Play.beginAt,Play.step,Play.goal,Play.filled,
    Play.respond,Play.forbid,each,meet,joinF,md,pure_code,top]
theorem more (e : M.le u v') (t : Acts M u m w) : Acts M v' m w :=
  pass (fun a _ => M.persist a e) t
theorem take (e : Agree M u N v) (t : Acts N v m w) : Acts M u m w :=
  pass (fun a z => (e a z).mpr) t
end Acts
end IK.Double
