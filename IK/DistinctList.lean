import IK.TransduceReduction
/-!
A bit-stack program for removing duplicates from a list of self-delimiting
binary keys. Keep precisely the last occurrence, in the order used by
`Shared.uniq`. Each iteration removes one key, searches the remaining
suffix and either appends the key to the output or discards it.
-/
namespace IK.Resource.Transduce.Distinct
open Stack Stack.Code Stack.Code.Dict

def count := scan (fun _ _ => [true])
theorem count_poly : Poly count := scan_poly _ (.const _)
theorem counted (l : List Word) : count (pack l) = ones l.length := by
  rw [count,scanned]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,ih,List.length_cons]
    simp [ones,List.replicate_succ]

theorem missing (x : Word) (l : List Word) : Writer.find x l = l.length ↔ x ∉ l := by
  induction l with
  | nil => simp [Writer.find]
  | cons y l ih =>
    by_cases h : x = y <;> simp [Writer.find,h,ih]

theorem keep (x : Word) (l : List Word) :
    search (pair x (pack l)) = count (pack l) ↔ x ∉ l := by
  rw [found,counted,← missing]
  exact ⟨fun h => by simpa using congrArg List.length h,congrArg ones⟩

def consumeKey (s : Word) :=
  let w := left s
  let z := right s
  if w = [] then s else
  pair (right w) (if search w = count (right w) then z ++ pair (left w) [] else z)

theorem consume_poly : Poly consumeKey :=
  Realizes.identity.fst.ifNil Realizes.identity
    (Realizes.identity.fst.snd.pairOf (ifEq (Realizes.identity.fst.compose search_poly)
      (Realizes.identity.fst.snd.compose count_poly)
      (Realizes.identity.snd.append (Realizes.identity.fst.fst.pairOf (.const [])))
      Realizes.identity.snd))

/-- The extra two bits allow for a possible missing delimiter in each
projection, so this estimate applies also to noncanonical strings. -/
theorem projection (s : Word) : 2*(left s).length + (right s).length ≤ s.length := by
  have := measure s
  rw [left,right,List.length_take,List.length_drop]
  omega

theorem growth (s : Word) : (consumeKey s).length ≤ s.length+2 := by
  have := projection s
  have := projection (left s)
  unfold consumeKey
  dsimp only
  split
  · omega
  · rw [pair_length]; split
    · rw [List.length_append,pair_length,List.length_nil]; omega
    · omega

def uniqueKeys (w : Word) := right (iter consumeKey (pair w []) w.length)
theorem uniqueKeys_poly : Poly uniqueKeys := by
  have b := Bound.base 0
  have u := ((b.mul (Bound.const 0 4)).add (Bound.const 0 1))
  have p := Realizes.iterate (Realizes.identity.pairOf (.const []))
    Realizes.identity consume_poly u (by
      intro w n j e q
      have t := repeat_bound consumeKey 2 growth (pair w []) j
      simp only [id,pair_length,List.length_nil] at *
      omega)
  exact p.snd

theorem invariant (l : List Word) (z : Word) (n) (h : (pack l).length ≤ n) :
    iter consumeKey (pair (pack l) z) n = pair [] (z ++ pack (Shared.uniq l)) := by
  induction l generalizing z n with
  | nil =>
    simp only [Shared.uniq,pack,List.append_nil]
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [iter,show consumeKey (pair [] z) = pair [] z by simp [consumeKey],ih]
  | cons x l ih =>
    have e : pair x (pack l) ≠ [] := by
      intro t; have := congrArg List.length t; simp [pack] at this
    simp only [pack,pair_length] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [iter,consumeKey]
      simp only [left_pair,right_pair,if_neg e,pack,keep,Shared.uniq,Shared.mem]
      by_cases t : x ∈ l
      · simp only [t,not_true_eq_false,if_false,if_true]
        exact ih z n (by omega)
      · simp only [t,not_false_eq_true,if_true,if_false]
        rw [ih _ n (by omega),List.append_assoc]
        simp [pack,pair,frame]

theorem uniqueKeys_pack (l : List Word) :
    uniqueKeys (pack l) = pack (Shared.uniq l) := by
  rw [uniqueKeys,invariant _ _ _ (Nat.le_refl _),right_pair,List.nil_append]

theorem map_uniq {α : Type} [DecidableEq α] (c : α → Word)
    (u : ∀ a b, c a = c b → a = b) (l : List α) :
    Shared.uniq (l.map c) = (Shared.uniq l).map c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have v (t : List α) : c x ∈ t.map c ↔ x ∈ t :=
      ⟨fun h => by
        obtain ⟨b,e,g⟩ := List.mem_map.mp h
        rwa [← u _ _ g],List.mem_map_of_mem⟩
    simp only [List.map_cons,Shared.uniq,ih]
    simp only [v]
    split <;> rfl
end IK.Resource.Transduce.Distinct
