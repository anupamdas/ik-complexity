import IK.QueryRouting
/-! An elementary ceiling on successful queries would imply
TOWER-completeness for full IK4. The ceiling remains a hypothesis.
Its computability is unnecessary, since an explicit tower majorises it. -/
namespace IK.Complexity
open F Resource Resource.Stack Resource.Stack.Code Resource.Schema Emit Transduce
  Input Classification Round Established IPC Machine Profiles

theorem sufficient {a : Formula} {r : Nat} {e : Nat → Nat} (h : Ceiling e Nat)
    (u : a.md ≤ 2) (z : e a.len ≤ r) :
    Succeeds true a.subs a r ↔ Valid .k4 a := by
  constructor
  · intro s
    exact (Round.eventual (fun _ x => x)).mpr ⟨_,s⟩
  · intro v
    obtain ⟨i,b,t⟩ := h a u v
    rw [stage,atomized] at t
    exact increase t (Nat.le_trans b z)

theorem majorize {e : Nat → Nat} {i} (h : Bound i e) :
    ∃ r, Unary i r ∧ ∀ a : Formula, e a.len ≤ r (bits a).length := by
  obtain ⟨p,h,t⟩ := h
  obtain ⟨k,u⟩ := TM.power_majorant h
  have g := (Unary.width k).tower_height i
  rw [Nat.zero_add] at g
  exact ⟨_,g,fun a => Nat.le_trans (t _)
    (tower_mono (Nat.le_trans (u _) (Nat.pow_le_pow_left (Nat.add_le_add_right (size a) 2) k)) i)⟩

theorem ceiling_map {e : Nat → Nat} {i} (h : Ceiling e Nat) (u : Bound i e) (v) :
    Elementary (Writer.Target .k4 v 2) (lang true v (fun _ => True)) := by
  obtain ⟨r,p,t⟩ := majorize u
  have b := (Scan.poly_within 2).lift (Nat.zero_le i)
  refine ⟨i,_,b.ifNil (.const []) (frames p Realizes.identity),fun w => ?_⟩
  by_cases q : Scan.within 2 w = []
  · rw [if_pos q]; apply iff_of_false (bad _ _ _)
    rintro ⟨a,rfl,m,_⟩
    exact (Scan.check_spec _ 2).mpr ⟨a,(canonical_iff ..).mpr rfl,m⟩ q
  obtain ⟨a,g,m⟩ := (Scan.check_spec w 2).mp q
  obtain rfl := (canonical_iff ..).mp g
  rw [if_neg q]
  change lang true v _ (Classification.pair (r (bits a).length) a) ↔ _
  rw [encoded _ _ _ _ (show True from trivial) (fun _ => m),Query,stage,atomized,sufficient h m (t a)]
  simp [Writer.Target,Input.unique,m]

theorem ceiling {e : Nat → Nat} {i} (h : Ceiling e Nat) (u : Bound i e) (v : Bool) :
    TowerComplete (Classification.full .k4 v) := by
  have q := (ceiling_map h u v).thenDo (H:=Input.Language v)
    ⟨_,total_unroll true,fun w => by simpa using language true v (fun _ => true) w⟩
  obtain ⟨k,f,p,t⟩ := q
  exact ⟨pre_time v ⟨_,_,flatten_poly.comp p,fun w =>
    (t _).trans (flat_correct (by decide : Logic.k4 ≠ .k) v (Nat.le_refl _) w)⟩,
    transitive .k4 v⟩
end IK.Complexity
