import IK.AuditMachines
import IK.AuditHeight
import IK.Paper
import IK.GridCode

/-!
Derive the classifications with a deterministic one-tape reference model,
fixed powers, F3 and fixed F2 iterates. Use an independently stated
semantics for nonempty frames and hereditary valuations. Formula syntax,
binary serialization and the finite game and round predicates are shared.
-/
namespace AuditClaims
open IK IK.Resource IK.Profiles AuditMachine AuditHeight

structure Frame (X : Type) where
  up : X → X → Prop
  edge : X → X → Prop
  le_refl : ∀ x, up x x
  le_trans : ∀ {x y z}, up x y → up y z → up x z
  source : ∀ {x y z}, edge x y → up x z → ∃ t, edge z t ∧ up y t
  target : ∀ {x y z}, edge x y → up y z → ∃ t, edge t z ∧ up x t

variable {X : Type} (G : Frame X) (V : Nat → X → Prop)
def Extra (J : Logic) : Prop :=
  (J ≠ .k → ∀ x y z, G.edge x y → G.edge y z → G.edge x z) ∧
  (J = .s4 → ∀ x, G.edge x x)

def Persistent := ∀ p x y, G.up x y → V p x → V p y

def forces : X → F Nat → Prop
  | x, .atom i => V i x
  | _, .bot => False
  | x, .conj a b => forces x a ∧ forces x b
  | x, .disj a b => forces x a ∨ forces x b
  | x, .impl a b => ∀ y, G.up x y → forces y a → forces y b
  | x, .box a => ∀ y z, G.up x y → G.edge y z → forces z a
  | x, .dia a => ∃ y, G.edge x y ∧ forces y a

def TrueOn (J : Logic) (a : F Nat) : Prop :=
  ∀ (X : Type), Nonempty X → ∀ G : Frame X, Extra G J →
    ∀ V, Persistent G V → ∀ x, forces G V x a

def modelFrame (M : Model Nat) : Frame M.W :=
  ⟨M.le,M.R,M.refl,M.trans,M.forth,M.back⟩

theorem forcing (M : Model Nat) (a : F Nat) (x : M.W) :
    forces (modelFrame M) M.V x a ↔ M.sat a x := by
  induction a generalizing x with
  | atom | bot => rfl
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [forces,Model.sat,i,j] <;> rfl
  | dia a i => simp only [forces,Model.sat,i] <;> rfl
  | box a i =>
    simp only [forces,Model.sat,i]
    exact ⟨fun h y t z r => h y z t r,fun h y z t r => h y t z r⟩

theorem extra (M : Model Nat) (J : Logic) : Extra (modelFrame M) J ↔ Fits J M := by
  cases J <;> simp [Extra,modelFrame,Fits,Model.Tr,Model.ReflR]

theorem valid (J : Logic) (a : F Nat) : Valid J a ↔ TrueOn J a := by
  constructor
  · intro h X _ G g V p x
    let M : Model Nat := ⟨X,G.up,G.edge,V,G.le_refl,G.le_trans,G.source,G.target,
      fun {i y z} => p i y z⟩
    exact (forcing M a x).mpr (h M ((extra M J).mp g) x)
  · intro h M g x
    exact (forcing M a x).mp
      (h M.W ⟨x⟩ (modelFrame M) ((extra M J).mpr g) M.V (fun _ _ _ => M.mono) x)

def answers (v : Bool) (P : Prop) := if v then P else ¬ P
def formulas (J : Logic) (v : Bool) (test : Nat → Prop) (w : Bits) :=
  ∃ a : F Nat, Input.bits a = w ∧ test a.md ∧ answers v (TrueOn J a)

theorem polarity (v : Bool) (P : Prop) : (P ↔ v = true) ↔ answers v P := by
  cases v <;> simp [answers]

theorem full (J v) : Classification.full J v = formulas J v (fun _ => True) := by
  funext w
  apply propext
  simp only [Classification.full, formulas, true_and, polarity, valid]

theorem restricted (J v d) : Writer.Target J v d = formulas J v (· ≤ d) := by
  funext w
  apply propext
  simp only [Writer.Target,formulas,polarity,valid]

/-- F3 with a cofinal family of explicit elementary preprocessing functions. -/
def Tower (A : Language) := ∃ k, UsesTime A (fun n => F3 (tower n k))

/-- Ordinary all-words reduction in elementary time. -/
def Elementary (A B : Language) :=
  ∃ k f, Writes f (fun n => iterate F2 n k) ∧ ∀ x, A x ↔ B (f x)

def Hard (B : Language) := ∀ A, Tower A → Elementary A B
def TopComplete (B : Language) := Tower B ∧ Hard B

theorem top (L : Language) : TowerTime L ↔ Tower L := by
  simp only [towerTime_effective,Tower,AuditMachine.time]

theorem many (L K : Language) : ElementaryReduction L K ↔ Elementary L K := by
  rw [elementaryReduction_iff]
  simp only [Elementary,writes]
  constructor
  · rintro ⟨k,f,q,e⟩
    exact ⟨k,f,q,fun x => (e x).symm⟩
  · rintro ⟨k,f,q,e⟩
    exact ⟨k,f,q,fun x => (e x).symm⟩

theorem hard (L : Language) : TowerHard L ↔ Hard L := by
  simp only [TowerHard, Hard, top, many]

theorem topComplete (L : Language) : TowerComplete L ↔ TopComplete L := by
  simp only [TowerComplete, TopComplete, top, hard]

/-- Theorem 1.1 at both polarities, with no machine implementation premises. -/
theorem ik (v : Bool) :
    (∀ d, Complete d (formulas .k v (· ≤ d))) ∧
    TopComplete (formulas .k v (fun _ => True)) := by
  obtain ⟨s,t⟩ := Paper.main v
  constructor
  · intro d
    rw [← restricted]
    exact (complete ..).mp (s d)
  · rw [← full]
    exact (topComplete ..).mp t

/-- The complexity claims of Theorem 1.3, including both translations. -/
theorem transitive (J : Logic) (h : J ≠ .k) (v : Bool) :
    let A := formulas J v (fun _ => True)
    Complete 1 (formulas J v (· ≤ 1)) ∧ Hard A ∧
      ∀ d, 2 ≤ d → Hard (formulas J v (· ≤ d)) ∧
      Reduces 0 A (formulas J v (· ≤ d)) ∧ Reduces 0 (formulas J v (· ≤ d)) A := by
  obtain ⟨a,b,c,_⟩ := Paper.transitive J h v
  simp only [full,restricted,hard,reduces,complete] at a b c
  exact ⟨a,b,c⟩

theorem shallow (J : Logic) (v : Bool) {d} (h : d ≤ 1) :
    Complete d (formulas J v (· ≤ d)) := by
  rw [← restricted]
  exact (complete ..).mp (Complexity.shallow _ _ h)

/-- The finite square game on the two explicit word formats. -/
theorem boards :
    (∀ d, 1 ≤ d → Complete d (GridCode.constant d)) ∧ TopComplete GridCode.uniform :=
  ⟨fun _ h => (complete ..).mp (GridCode.constant_complete h),
   (topComplete ..).mp GridCode.uniform_complete⟩

open IK.Complexity IK.Classification IK.Resource.Stack IK.Resource.Stack.Code
     IK.Resource.Transduce IK.Resource.Input IK.Emit

theorem rounds (b v : Bool) :
    (∀ d, Complete d (raw b v (· = d)) ∧ Complete d (lang b v (· = d))) ∧
    TopComplete (raw b v (fun _ => True)) ∧ TopComplete (lang b v (fun _ => True)) := by
  simpa only [AuditMachine.complete,topComplete] using Paper.budgets b v

/-- Two fixed, polynomial-time maps work for every budget filter and
both polarities. The transducers do not take a predicate as an input. -/
def UniformPair (A B : Bool → (Nat → Prop) → Language) :=
  ∃ (f g : Bits → Bits) (i j : Nat), Writes f (budget 0 i) ∧ Writes g (budget 0 j) ∧
    ∀ v R w, (A v R w ↔ B v R (f w)) ∧ (B v R w ↔ A v R (g w))

theorem exportPoly (b : Bool) : Poly (exportQ b) :=
  field_poly.append ((total_unroll b).cons false)

theorem importPoly (b : Bool) : Poly (importQ b) :=
  (Scan.compiled field_poly rest_poly).ifNil (.const []) (convert_poly b)

theorem limited_uniform (b : Bool) : UniformPair (lang b) family := by
  obtain ⟨i,u⟩ := (cost ..).mp (exportPoly b).tape
  obtain ⟨j,v⟩ := (cost ..).mp (importPoly b).tape
  exact ⟨_,_,i,j,u,v,fun _ _ _ => ⟨(exported ..).symm,(imported ..).symm⟩⟩

/-- Retain the actual two maps from QueryRouting instead of hiding them
inside Existentials. These proofs adapt normalize_spec and include_query. -/
theorem normalize_map (b v : Bool) (R : Nat → Prop) (s : Bits) :
    lang b v R (normalize_packet b s) ↔ raw b v R s := by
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
def includeMap (b : Bool) (s : Bits) := if legal b s = [] then [] else s
theorem include_map (b v : Bool) (R : Nat → Prop) (s : Bits) :
    raw b v R (includeMap b s) ↔ lang b v R s := by
  unfold includeMap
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

theorem fully_uniform (b : Bool) : UniformPair (raw b) family := by
  have m : Poly (includeMap b) :=
    (legal_poly b).ifNil (Realizes.const []) Realizes.identity
  obtain ⟨i,u⟩ := (cost ..).mp ((normalize_cost b).compose (exportPoly b)).tape
  obtain ⟨j,v⟩ := (cost ..).mp ((importPoly b).compose m).tape
  refine ⟨_,_,i,j,u,v,fun a R w => ?_⟩
  exact ⟨(normalize_map b a R w).symm.trans (exported ..).symm,
    (imported b a R w).symm.trans (include_map ..).symm⟩

/-- No unconditional upper bound for IK4 is used or inferred here. -/
theorem conditional {e : Nat → Nat} {i} (h : Round.Ceiling e Nat)
    (u : Resource.Bound i e) (v : Bool) :
    TopComplete (formulas .k4 v (fun _ => True)) := by
  rw [← full]
  exact (topComplete ..).mp (Complexity.ceiling h u v)

end AuditClaims
