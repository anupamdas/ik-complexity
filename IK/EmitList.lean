import IK.EmitBase
namespace IK.Emit
open Resource Resource.Stack Resource.Stack.Code Dict Classical
variable {X α β : Type} {e : X → Word} {c : α → Word} {k : β → Word}
  {l r : X → List α} {f : X → α → Word}

def collect (g : Word → Word → Word) (s : Word) :=
  right (iter (tick g (left s)) (pair (right s) []) s.length)

theorem collect_poly {g : Word → Word → Word} (a : BinaryPoly g) : Poly (collect g) := by
  obtain ⟨B,h,u⟩ := a
  have b := Bound.base 0
  have c := Bound.const 0 1
  have d := Bound.const 0 2
  have z : Bound 0 (fun n => B (2*n+n+1)) := (((d.mul b).add b).add c).compose h
  have p := tick_poly g ⟨B,h,u⟩
  have r := Realizes.paramIterate (step:=fun w => tick g (left w))
    (Realizes.identity.snd.pairOf (Realizes.const [])) Realizes.identity
    (p.apply Realizes.identity.fst.fst Realizes.identity.snd)
    (((d.mul b).add c).add (b.mul z)) (by
      intro w n j e q
      have jn : j ≤ n := Nat.le_trans q e
      have i (s : Word) (v : s.length ≤ n) : (g (left w) s).length ≤ B (2*n+n+1) := by
        have := fst_size w
        have := u.output (w:=pair (left w) s) (n:=2*n+n+1) (by rw [pair_length]; omega)
        simpa using this
      have t := walk g i j (right w) [] (Nat.le_trans (snd_size w) e)
      have := Nat.mul_le_mul_right (B (2*n+n+1)) jn
      have := snd_size w
      simp only [List.length_nil,id] at t ⊢; omega)
  exact r.snd

theorem collect_ok (g : Word → Word → Word) (w : Word) (l : List Word) :
    collect g (pair w (pack l)) = l.flatMap (g w) := by
  rw [collect,left_pair,right_pair,invariant _ _ _ _ _ (by rw [pair_length]; omega),
    right_pair,List.nil_append]

theorem L.flat (a : L e c l) (b : W (extend e c) (fun z => f z.1 z.2)) :
    W e (fun x => (l x).flatMap (f x)) := by
  obtain ⟨g,p,t⟩ := b
  let r := fun v w => g (pair v w)
  have q : BinaryPoly r := (Realizes.identity.fst.pairOf Realizes.identity.snd).compose p
  apply (((W.input e).both a).map (collect_poly q)).congr
  intro x; rw [collect_ok,List.flatMap_map]
  exact congrArg (fun h => (l x).flatMap h) (funext fun y => t (x,y))

theorem L.const (l : List α) : L e c (fun _ => l) := W.const _
theorem L.append (a : L e c l) (b : L e c r) : L e c (fun x => l x ++ r x) :=
  (W.append a b).congr (by intro x; rw [List.map_append,pack_append])
theorem L.weaken {k : β → Word} (a : L e c l) : L (extend e k) c (fun z => l z.1) :=
  W.weaken a
theorem L.single {f : X → α} (a : W e (fun x => c (f x))) :
    L e c (fun x => [f x]) := a.both (.const [])

theorem L.map {f : X → α → β} (a : L e c l)
    (b : W (extend e c) (fun z => k (f z.1 z.2))) :
    L e k (fun x => (l x).map (f x)) := by
  apply (a.flat (f:=fun x y => pair (k (f x y)) []) (b.both (.const []))).congr
  intro x; dsimp only; generalize l x = v
  induction v with
  | nil => rfl
  | cons y v ih => simp only [List.flatMap_cons,ih,List.map_cons,pack]; simp [pair,frame]

theorem L.flatMap {f : X → α → List β} (a : L e c l)
    (b : L (extend e c) k (fun z => f z.1 z.2)) :
    L e k (fun x => (l x).flatMap (f x)) := by
  apply (a.flat (f:=fun x y => pack ((f x y).map k)) b).congr
  intro x; dsimp only; generalize l x = v
  induction v with
  | nil => rfl
  | cons y v ih => simp only [List.flatMap_cons,ih,List.map_append,pack_append]

theorem L.filter {p : X → α → Bool} (a : L e c l)
    (b : B (extend e c) (fun z => p z.1 z.2 = true)) :
    L e c (fun x => (l x).filter (p x)) := by
  apply (a.flat (f:=fun x y => if p x y then pair (c y) [] else [])
    (b.branch (argument.both (.const [])) (.const []))).congr
  intro x; dsimp only; generalize l x = v
  induction v with
  | nil => rfl
  | cons y v ih =>
    rw [List.flatMap_cons,List.filter_cons,ih]; split
    · simp [pack,pair,frame]
    · rfl
end IK.Emit
