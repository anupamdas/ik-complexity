import IK.EmitKeys
namespace IK.Emit
open F Resource Resource.Stack Resource.Stack.Code Dict Classical Select Rank Tile
variable {X α β : Type} {e : X → Word} {c : α → Word} {k : β → Word}
 {v : X → α} {f : X → α → Word}

theorem W.byList (h : W e (fun x => c (v x))) (l : List α)
    (u : ∀ a b, c a = c b → a = b) (p : ∀ a, W e (fun x => f x a)) :
    ∃ r, Poly r ∧ ∀ x, v x ∈ l → r (e x) = f x (v x) := by
  induction l with
  | nil => exact ⟨_,Realizes.const [],by simp⟩
  | cons a l ih =>
    obtain ⟨r,t,m⟩ := ih
    obtain ⟨s,z,j⟩ := h
    obtain ⟨q,y,g⟩ := p a
    refine ⟨_,Dict.ifEq z (.const (c a)) y t,?_⟩
    intro x h
    rw [j]
    by_cases b : v x = a
    · simp [b,g]
    · rw [if_neg (mt (u _ _) b),m _ ((List.mem_cons.mp h).resolve_left b)]

theorem W.finite (h : W e (fun x => c (v x))) (l : List α)
    (t : ∀ a, a ∈ l) (u : ∀ a b, c a = c b → a = b)
    (p : ∀ a, W e (fun x => f x a)) : W e (fun x => f x (v x)) := by
  obtain ⟨r,g,m⟩ := h.byList (f:=f) l u p
  exact ⟨r,g,fun x => m x (t _)⟩

theorem W.byTag {v : X → Tag} {f : X → Tag → Word} (h : W e (fun x => tag (v x)))
    (p : ∀ a, W e (fun x => f x a)) : W e (fun x => f x (v x)) :=
  h.finite [.any,.first,.last,.step] (by intro a; cases a <;> simp)
    (by intro a b; cases a <;> cases b <;> simp [tag]) p

theorem W.byBit {v : X → Bool} {f : X → Bool → Word} (h : W e (fun x => [v x]))
    (p : ∀ a, W e (fun x => f x a)) : W e (fun x => f x (v x)) :=
  W.finite (c:=fun a => [a]) h [true,false] (by intro a; cases a <;> simp)
    (by intro a b; simp) p

def sumCode (c : α → Word) (k : β → Word) : α ⊕ β → Word
 | .inl a => false::c a
 | .inr b => true::k b

theorem W.sum {f : X → α ⊕ β → Word}
    (l : W (extend e c) (fun z => f z.1 (.inl z.2)))
    (r : W (extend e k) (fun z => f z.1 (.inr z.2))) :
    W (extend e (sumCode c k)) (fun z => f z.1 z.2) := by
  obtain ⟨p,h,u⟩ := l
  obtain ⟨q,g,t⟩ := r
  let v : Word → Word := fun w => pair (Code.left w) (Code.right w).tail
  have y : Poly v := Realizes.identity.fst.pairOf Realizes.identity.snd.tail
  refine ⟨_,Dict.ifEq (Realizes.identity.snd.take (.const [true])) (.const [true])
    (y.compose g) (y.compose h),?_⟩
  rintro ⟨x,a|b⟩
  · simpa [extend,v,id,left_pair,right_pair,sumCode,List.length_cons,List.length_nil,
      List.take_succ_cons,List.take_zero,List.tail_cons] using u (x,a)
  · simpa [extend,v,id,left_pair,right_pair,sumCode,List.length_cons,List.length_nil,
      List.take_succ_cons,List.take_zero,List.tail_cons,if_true] using t (x,b)

theorem W.tail {g : X → Word} (h : W e g) : W e (fun x => (g x).tail) :=
  h.map Realizes.identity.tail
end IK.Emit
