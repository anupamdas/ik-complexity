import IK.DictCompare
namespace IK.Resource.Stack.Code.Dict

theorem measure (w : Word) : (field w).length + (rest w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    cases b
    · have h := field_frame 0 w; have g := rest_frame 0 w
      change field (false::w) = [] at h
      change rest (false::w) = w at g
      simp [h,g]
    · have h : field (true::w) = true::field w := by
        unfold field
        rw [List.reverse_cons,List.foldl_append]; rfl
      have g : rest (true::w) = rest w := rfl
      rw [h,g,List.length_cons,List.length_cons]; omega

theorem snd_size (s : Word) : (right s).length ≤ s.length := by
  have := measure s
  rw [right,List.length_drop]; omega

theorem fst_size (s : Word) : (left s).length ≤ s.length := by
  have := measure s
  rw [left,List.length_take]; omega

theorem repeat_bound (f : Word → Word) (k) (e : ∀ s, (f s).length ≤ s.length+k)
    (w : Word) (i) : (iter f w i).length ≤ w.length + i*k := by
  induction i generalizing w with
  | zero => simp [iter]
  | succ i ih =>
    rw [iter,Nat.succ_mul]
    have := ih (f w); have := e w; omega

def pack : List Word → Word
 | [] => []
 | w::s => pair w (pack s)

def next (w s : Word) : Word :=
  if rest s = [] then s
  else if left w = left (rest s) then s
  else true::(field s ++ false::right (rest s))

theorem advance : BinaryPoly next := by
  have y : Poly (fun s => rest (right s)) := Realizes.identity.snd.compose rest_poly
  have z : Poly (fun s => field (right s)) := Realizes.identity.snd.compose field_poly
  exact y.ifNil Realizes.identity.snd (ifEq Realizes.identity.fst.fst y.fst
    Realizes.identity.snd ((z.append (y.snd.cons false)).cons true))

theorem growth (w s) : (next w s).length ≤ s.length+2 := by
  have := measure s; have := snd_size (rest s)
  unfold next; split; omega
  split; omega
  simp only [List.length_cons,List.length_append]; omega

def search (w : Word) := field (iter (next w) (false::right w) (right w).length)

theorem search_poly : Poly search := by
  have b := Bound.base 0
  have e : Bound 0 (fun n => n+1+n*2) :=
    (b.add (Bound.const 0 1)).add (b.mul (Bound.const 0 2))
  have m := Realizes.paramIterate (Realizes.identity.snd.cons false)
    Realizes.identity.snd advance e (by
    intro w n i h j
    have t := repeat_bound (next w) 2 (growth w) (false::right w) i
    have := snd_size w
    simp only [id,List.length_cons] at *; omega)
  exact m.compose field_poly

theorem stopped (w y : Word) (h : next w y = y) (i : Nat) : iter (next w) y i = y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iter,h,ih]

theorem find_at (x : Word) (l : List Word) (w : Word) (e : left w = x)
    (t r) (g : (pack l).length ≤ t) :
    field (iter (next w) (frame r (pack l)) t) = ones (Writer.find x l + r) := by
  induction l generalizing t r with
  | nil =>
    rw [stopped w _ (by simp [next,pack]),field_frame,Writer.find,Nat.zero_add]
  | cons y l ih =>
    by_cases q : x = y
    · subst y
      rw [stopped w _ (by simp [next,pack,e]),field_frame,Writer.find,if_pos rfl,Nat.zero_add]
    · have z : next w (frame r (pack (y::l))) = frame (r+1) (pack l) := by
        have v : pair y (pack l) ≠ [] := by
          intro f; have := pair_length y (pack l); rw [f] at this; simp at this
        simp only [next,rest_frame,pack,if_neg v,e,left_pair,if_neg q,field_frame,right_pair]
        simp [frame,ones,List.replicate_succ]
      simp only [pack,pair_length] at g
      cases t with
      | zero => omega
      | succ t =>
        rw [iter,z,ih _ _ (by omega),Writer.find,if_neg q]
        congr 1; omega

@[simp] theorem found (x : Word) (l : List Word) :
    search (pair x (pack l)) = ones (Writer.find x l) := by
  rw [search,right_pair]
  exact find_at x l _ (left_pair ..) _ 0 (Nat.le_refl _)

def atom (w : Word) := Input.bits (.atom (search w).length)

theorem program : TapeCost 0 atom := (Index.atom search_poly).tape
@[simp] theorem atom_at (x : Word) (l : List Word) :
    atom (pair x (pack l)) = Input.bits (.atom (Writer.find x l)) := by simp [atom]
end IK.Resource.Stack.Code.Dict
