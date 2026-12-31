import IK.MachinePath
import IK.Routes
/-! An explicit first-hit bound. The tape beyond the space budget
is unchanged, so the first-hit prefix has no repeated marked word. -/
namespace IK.Machine.TM
open Profiles
variable {Q σ : Type} (M : TM Q σ) {N s t : Nat} {c : Config Q σ}

def snapshot (s : Nat) (c : Config Q σ) := (List.range s).map (code c)

def words : Nat → List (List (Mark Q σ))
 | 0 => [[]]
 | n+1 => cross List.cons M.alphabet (words n)

theorem count (n : Nat) : (M.words n).length = M.alphabet.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,cross_length,ih,Nat.pow_succ,Nat.mul_comm]

theorem member (z : List (Mark Q σ)) : z ∈ M.words z.length := by
  induction z with
  | nil => exact List.mem_cons_self
  | cons h t ih => exact cross_mem List.cons (M.all h) ih

theorem snapshot_mem (n : Nat) (c : Config Q σ) : snapshot n c ∈ M.words n := by
  have t := M.member (snapshot n c)
  rwa [show (snapshot n c).length = n by simp [snapshot]] at t

theorem unchanged (h : c.head < s) (b : M.safe s c t) (i : Nat) (e : s ≤ i) :
    (M.run c t).tape i = c.tape i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u : M.safe s c t := fun j y => b j (by omega)
    have z := M.stays h u
    rw [run,after]
    simp only [if_neg (show i ≠ (M.run c t).head by omega)]
    exact ih u

theorem injective {a b : Nat} (h : c.head < s) (l : M.safe s c a) (r : M.safe s c b)
    (e : snapshot s (M.run c a) = snapshot s (M.run c b)) :
    M.run c a = M.run c b := by
  have eq (i) (v : i < s) : code (M.run c a) i = code (M.run c b) i := by
    have d := congrArg (fun z : List (Mark Q σ) => z[i]?) e
    simpa [snapshot,List.getElem?_map,List.getElem?_range v] using d
  have ha := M.stays h l
  have ea := congrArg Prod.snd (eq _ ha)
  have he : (M.run c a).head = (M.run c b).head := by
    by_cases v : (M.run c a).head = (M.run c b).head
    · exact v
    · simp [code,v] at ea
  have se : (M.run c a).state = (M.run c b).state := by simpa [code,he] using ea
  have te : (M.run c a).tape = (M.run c b).tape := by
    funext i
    by_cases u : i < s
    · exact congrArg Prod.fst (eq i u)
    · rw [M.unchanged h l i (by omega),M.unchanged h r i (by omega)]
  generalize M.run c a = x at he se te ⊢
  generalize M.run c b = y at he se te ⊢
  cases x; cases y; simp_all only [Config.mk.injEq,and_self]

theorem first {P : Nat → Prop} (h : P t) :
    ∃ j, j ≤ t ∧ P j ∧ ∀ i, i < j → ¬P i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃ i, i < t ∧ P i
    · obtain ⟨i,u,v⟩ := e
      obtain ⟨j,l,w⟩ := ih i u v
      exact ⟨j,by omega,w⟩
    · exact ⟨t,Nat.le_refl _,h,fun i u r => e ⟨i,u,r⟩⟩

theorem before_hit (b : M.accepting (M.run c t).state = true)
    (e : ∀ i, i < t → ¬M.accepting (M.run c i).state = true)
    {i j : Nat} (a : i < j) (d : j ≤ t) : M.run c i ≠ M.run c j := by
  intro u
  apply e (i + (t-j)) (by omega)
  rw [run_add,u,← run_add,Nat.add_sub_of_le d]
  exact b

theorem hit_bound (h : c.head < s) (v : M.safe s c t)
    (b : M.accepting (M.run c t).state = true)
    (e : ∀ i, i < t → ¬M.accepting (M.run c i).state = true) :
    t+1 ≤ 2^(M.alphabet.length * s) := by
  let f (i) := snapshot s (M.run c i)
  have d : ((List.range (t+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=t+1))
    intro i j l r g k
    have a := List.mem_range.mp l
    have a' := List.mem_range.mp r
    have y : M.run c i = M.run c j := M.injective h
      (fun z p => v z (by omega)) (fun z p => v z (by omega)) k
    by_cases q : i < j
    · exact M.before_hit b e q (by omega) y
    · exact M.before_hit b e (show j < i by omega) (by omega) y.symm
  have r : (List.range (t+1)).map f ⊆ M.words s := by
    intro x g
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
    exact M.snapshot_mem s _
  have j := Diagram.nodup_le d r
  rw [List.length_map,List.length_range,count] at j
  rw [Nat.pow_mul]
  exact Nat.le_trans j (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)

end IK.Machine.TM
