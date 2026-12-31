import IK.MatrixSound
/-! Serialize three binary matrices on a square grid. A covering list
of worlds can be padded using arbitrary repetitions. Every point of
the original model still occurs among the first n rows. -/
namespace IK.Matrix
open F Resource Resource.Input Resource.Stack Resource.Scan Classical
variable {w s : Word} {n i j k x y : Nat} {a b : Formula}

def loc (n k i x : Nat) := k*n*n+i*n+x

theorem stride {x y i j : Nat} (a : x < n) (b : y < n) (h : i*n+x = j*n+y) : i = j ∧ x = y := by
  have t : i = j := by
    rcases Nat.lt_trichotomy i j with u|u|u
    · have r := Nat.mul_le_mul_right n (show i+1 ≤ j from u)
      rw [Nat.succ_mul] at r
      omega
    · exact u
    · have r := Nat.mul_le_mul_right n (show j+1 ≤ i from u)
      rw [Nat.succ_mul] at r
      omega
  subst j
  exact ⟨rfl,Nat.add_left_cancel h⟩

theorem loc_unique {l : Nat} (a : i < n) (b : j < n) (c : x < n) (d : y < n)
    (e : loc n k i x = loc n l j y) : k = l ∧ i = j ∧ x = y := by
  simp only [loc,← Nat.add_mul] at e
  obtain ⟨t,rfl⟩ := stride c d e
  obtain ⟨rfl,rfl⟩ := stride a b t
  exact ⟨rfl,rfl,rfl⟩

theorem loc_lt (a : k < 3) (b : i < n) (c : x < n) : loc n k i x < width n := by
  have u := Nat.mul_le_mul_right n (show k+1 ≤ 3 from a)
  rw [Nat.succ_mul] at u
  have v := Nat.mul_le_mul_right n (show k*n+i+1 ≤ 3*n by omega)
  rw [Nat.succ_mul,Nat.add_mul] at v
  unfold loc width
  omega

def Payload := Nat → Nat → Nat → Prop

def block (n : Nat) (R : Payload) (z : Nat) :=
  ∃ k, k < 3 ∧ ∃ i, i < n ∧ ∃ x, x < n ∧ loc n k i x = z ∧ R k i x

noncomputable def pack (n : Nat) (R : Payload) : Word :=
  (List.range (width n)).map fun z => decide (block n R z)

theorem pack_length (n : Nat) (R : Payload) : (pack n R).length = width n := by simp [pack]

theorem bit_pack (R : Payload) (a : k < 3) (b : i < n) (c : x < n) :
    bit (pack n R) (loc n k i x) ↔ R k i x := by
  have u : loc n k i x < (List.range (width n)).length := by simpa using loc_lt a b c
  simp only [bit,pack,List.getElem?_map,List.getElem?_eq_getElem u,List.getElem_range,
    Option.map_some,Option.some.injEq,decide_eq_true_eq]
  change some (decide (block n R (loc n k i x))) = some true ↔ _
  rw [Option.some.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨l,_,j,d,y,e,h,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := loc_unique d b e c h
    exact r
  · exact fun g => ⟨k,a,i,b,x,c,rfl,g⟩

structure Cover (n : Nat) (M : Model Nat) where
  pt : Nat → M.W
  full : ∀ x, ∃ i, i < n ∧ pt i = x

variable {M : Model Nat}

theorem cover {B : Nat} (u : Profiles.Covered M B) (v : B ≤ n) (x : M.W) : Nonempty (Cover n M) := by
  obtain ⟨l,h,g⟩ := u
  refine ⟨⟨fun i => (l[i]?).getD x,?_⟩⟩
  intro y
  obtain ⟨i,a,r⟩ := List.getElem_of_mem (g y)
  exact ⟨i,by omega,by simp [List.getElem?_eq_getElem a,r]⟩

namespace Cover
variable (c : Cover n M)

def body (w : Word) : Payload
  | 0,i,x => M.le (c.pt i) (c.pt x)
  | 1,i,x => M.R (c.pt i) (c.pt x)
  | _,i,x => ∃ a : Formula, At w i a ∧ M.sat a (c.pt x)

noncomputable def code (w : Word) := pack n (c.body w)

theorem length (w : Word) : (c.code w).length = width n := pack_length .. 

theorem order (u : x < n) (v : y < n) :
    le n (c.code w) x y ↔ M.le (c.pt x) (c.pt y) := by
  have h := bit_pack (c.body w) (k:=0) (by decide) u v
  simpa only [loc,Nat.zero_mul,Nat.zero_add,code,le,body] using h

theorem link (u : x < n) (v : y < n) :
    edge n (c.code w) x y ↔ M.R (c.pt x) (c.pt y) := by
  have h := bit_pack (c.body w) (k:=1) (by decide) u v
  simpa only [loc,Nat.one_mul,code,edge,body] using h

theorem truth (h : w.length ≤ n) (g : At w i a) (v : x < n) :
    val n (c.code w) i x ↔ M.sat a (c.pt x) := by
  have u := bit_pack (c.body w) (k:=2) (by decide) (Nat.lt_of_lt_of_le g.lt h) v
  refine u.trans ⟨?_,fun t => ⟨a,g,t⟩⟩
  rintro ⟨b,t,f⟩
  rwa [g.unique t]

end Cover
end IK.Matrix
