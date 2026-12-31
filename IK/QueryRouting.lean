import IK.PreTime
namespace IK.Complexity
open F Resource Resource.Stack Resource.Stack.Code Resource.Schema Emit Transduce
  Input Classification Round Established IPC
def newText (b : Bool) (a : Formula) := if b then target a else a

theorem ready (b v : Bool) (a : Formula) (r) (g : a.md ≤ r) (R : Nat → Prop) (s : R r) :
    lang b v R (Classification.pair r (newText b a)) ↔ (Valid .k a ↔ v = true) := by
  cases b
  · exact delivery a g false v R s
  · obtain ⟨u,t⟩ := target_good a r g
    rw [newText,if_pos rfl,encoded _ _ _ _ s (fun _ => u),Query,stage,atomized]
    exact iff_congr t Iff.rfl

def convert (b : Bool) (s : Word) :=
  if s = [] then [] else if b then field s ++ false::compressed (rest s) else s
theorem convert_poly (b) : Poly (convert b) := by
  apply Realizes.identity.ifNil (.const [])
  cases b
  · exact Realizes.identity
  · exact field_poly.append ((rest_poly.compose compress_cost).cons false)

theorem translated (b : Bool) (a : Formula) (r) :
    convert b (deliver false a r) = Classification.pair r (newText b a) := by
  have t : deliver false a r = frame r (bits a) := rfl
  have g : frame r (bits a) ≠ [] := by simp [frame]
  rw [t,convert,if_neg g,rest_frame,field_frame,compress_ok]
  cases b <;> rfl

theorem send {v b} {R : Nat → Prop} {a : Formula} {r : Nat} (g : a.md ≤ r) (s : R r) :
    lang b v R (convert b (deliver false a r)) ↔ lang false v R (deliver false a r) := by
  rw [translated,ready _ _ _ _ g _ s,delivery _ g _ _ _ s]

theorem fixed_return (b v : Bool) (d) :
    Fast (Input.Fragment v d) (lang b v (fun r => r = d)) := by
  refine ⟨_,(Scan.with_budget d).compose (convert_poly b),fun w => ?_⟩
  rw [← inverse_fixed false v d w,returnQ.eq_def]
  cases canonical w with
  | none => exact iff_of_false (bad _ _ _) (bad _ _ _)
  | some a =>
    try dsimp only
    by_cases g : a.md ≤ d
    · rw [if_pos g]; exact send (a:=a) (R:=fun r => r=d) g rfl
    · rw [if_neg g]; exact iff_of_false (bad _ _ _) (bad _ _ _)

theorem all_return (b v : Bool) :
    Fast (Input.Language v) (lang b v (fun _ => True)) := by
  refine ⟨_,Scan.automatic_budget.compose (convert_poly b),fun w => ?_⟩
  rw [← inverse_uniform false v w,returnQ.eq_def]
  cases canonical w with
  | none => exact iff_of_false (bad _ _ _) (bad _ _ _)
  | some a => exact send (a:=a) (R:=fun _ => True) (Nat.le_refl _) trivial

theorem fixed_rounds (b v : Bool) (d : Nat) :
    SpaceComplete d (lang b v (fun r => r = d)) :=
  ⟨fixed_upper b v d,fun _ g => ((fixed_fast v g).thenDo (fixed_return b v d)).cost⟩

theorem unary_rounds (b v : Bool) : TowerComplete (lang b v (fun _ => True)) := by
  refine ⟨pre_time v ⟨0,_,total_unroll b,fun w => ?_⟩,
    fun _ g => ((tower_fast v g).thenDo (all_return b v)).cost⟩
  simpa using language b v (fun _ => true) w

def raw (b v : Bool) (R : Nat → Prop) (s : Word) :=
  ∃ (r : Nat) (a : Formula), Classification.pair r a = s ∧ R r ∧ Query b v a r

def normalized (b : Bool) (a : Formula) :=
  if b then Writer.number (flattenQuery a) else a

theorem normalize_query (b v : Bool) (a : Formula) (r) :
    (b = true → (normalized b a).md ≤ 2) ∧ (Query b v (normalized b a) r ↔ Query b v a r) := by
  cases b
  · exact ⟨by simp,Iff.rfl⟩
  · simp only [normalized,if_true,Writer.depth,Query,stage,atomized]
    rw [Exact.number_iff F.bot,← exact_stock]
    exact ⟨fun _ => flatten_md ..,Iff.rfl⟩

def normalize_packet (b : Bool) (s : Word) :=
  if Scan.well (rest s) = [] then [] else
    field s ++ (false::(if b then squash (rest s) else rest s))

theorem normalize_cost (b) : Poly (normalize_packet b) := by
  apply (rest_poly.compose Scan.poly_well).ifNil (.const [])
  cases b
  · exact field_poly.append (rest_poly.cons false)
  · simp only [if_true]; exact field_poly.append ((rest_poly.compose squash_cost).cons false)

theorem normalize_spec (b v : Bool) (R : Nat → Prop) :
    Fast (raw b v R) (lang b v R) := by
  refine ⟨_,normalize_cost b,fun s => ?_⟩
  by_cases u : Scan.well (rest s) = []
  · rw [normalize_packet,if_pos u]
    apply iff_of_false (bad _ _ _)
    rintro ⟨r,a,rfl,_⟩
    change Scan.well (rest (frame r (bits a))) = [] at u
    rw [rest_frame] at u
    exact (Scan.well_spec _).mpr ⟨a,rfl⟩ u
  obtain ⟨a,t⟩ := (Scan.well_spec _).mp u
  have p := Scan.parse_fields s
  rw [t,(canonical_iff ..).mpr rfl] at p
  generalize q : (field s).length = r at p
  have e := (parseQ_iff s r a).mp p
  clear q p
  have z : normalize_packet b s = Classification.pair r (normalized b a) := by
    rw [normalize_packet,if_neg u,t,squash_ok]
    have g : field s = ones r := by rw [← e]; exact field_frame .. 
    rw [g]; cases b <;> rfl
  rw [z,← e]
  obtain ⟨g,i⟩ := normalize_query b v a r
  constructor
  · rintro ⟨k,c,m,h,_,v⟩
    obtain ⟨rfl,rfl⟩ := Classification.unique m
    exact ⟨_,_,rfl,h,i.mp v⟩
  · rintro ⟨k,c,m,h,v⟩
    obtain ⟨rfl,rfl⟩ := Classification.unique m
    exact ⟨_,_,rfl,h,g,i.mpr v⟩

theorem include_query (b v : Bool) (R : Nat → Prop) :
    Fast (lang b v R) (raw b v R) := by
  refine ⟨_,(legal_poly b).ifNil (Realizes.const []) Realizes.identity,fun s => ?_⟩
  have good (r a) (e : Classification.pair r a = s) :
      legal b s ≠ [] ↔ (b = true → a.md ≤ 2) := by
    rw [legal_spec,← e]
    change (∃ t, canonical (rest (frame r (bits a))) = some t ∧ _) ↔ _
    rw [rest_frame,(canonical_iff ..).mpr rfl]
    simp
  constructor
  · rintro ⟨r,a,t,h,z⟩
    split at t
    · have f := (parseQ_iff ..).mpr t; contradiction
    · next q => exact ⟨_,_,t,h,(good _ _ t).mp q,z⟩
  · rintro ⟨r,a,t,h,j,z⟩
    rw [if_neg ((good _ _ t).mpr j)]
    exact ⟨_,_,t,h,z⟩

theorem raw_fixed (b v : Bool) (d) : SpaceComplete d (raw b v (fun r => r = d)) := by
  have a := (normalize_spec b v (fun r => r=d)).thenDo
    (H:=Input.Fragment v d) ⟨_,fixed_unroll b d,fragment b v d⟩
  obtain ⟨f,p,t⟩ := a
  exact ⟨pre_space v p t,fun _ h =>
    (((fixed_fast v h).thenDo (fixed_return b v d)).thenDo (include_query b v _)).cost⟩

theorem raw_unary (b v : Bool) : TowerComplete (raw b v (fun _ => True)) := by
  have a := (normalize_spec b v (fun _ => True)).thenDo
    (H:=Input.Language v) ⟨_,total_unroll b,fun w => by simpa using language b v (fun _ => true) w⟩
  exact ⟨pre_time v ⟨0,a⟩,fun _ h =>
    (((tower_fast v h).thenDo (all_return b v)).thenDo (include_query b v _)).cost⟩

theorem round_reductions (b v : Bool) (d) :
    ManyOne 0 (raw b v (fun r => r=d)) (Input.Fragment v d) ∧
    ManyOne 0 (Input.Fragment v d) (raw b v (fun r => r=d)) ∧
    ManyOne 0 (lang b v (fun r => r=d)) (Input.Fragment v d) ∧
    ManyOne 0 (Input.Fragment v d) (lang b v (fun r => r=d)) :=
  ⟨((normalize_spec b v _).thenDo ⟨_,fixed_unroll b d,fragment b v d⟩).cost,
    ((fixed_return b v d).thenDo (include_query b v _)).cost,
    fixed_test b v d,(fixed_return b v d).cost⟩
end IK.Complexity
