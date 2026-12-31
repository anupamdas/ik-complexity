import IK.ArenaTrace
/-! Equivalence of the word tests and the local and request clauses
of the diagram calculus. -/
namespace IK.Arena
open F Resource Resource.Input Resource.Stack Resource.Scan Diagram Profiles
variable {w s t : Word} {n i j l d k r x y : Nat} {a b : Formula}
  {p q c : Code Nat} {u v : List (Code Nat)} {A B : Fam Nat}

theorem box_local (h : Real w n s (r+1) x p) (e : Matrix.At w i a) :
    (∀ j, j < n → active n s (node n x j) → mark n s (node n x j) i) ↔
      ∀ c ∈ kids p, a ∈ lab c := by
  constructor
  · intro t c m
    obtain ⟨j,l,b,g⟩ := h.2.2 _ m
    exact (g.at e).mp (t j l b)
  · intro t j l b
    obtain ⟨c,m,g⟩ := h.2.1 j l b
    exact (g.at e).mpr (t _ m)

theorem dia_local (h : Real w n s (r+1) x p) (e : Matrix.At w i a) :
    (∃ j, j < n ∧ active n s (node n x j) ∧ mark n s (node n x j) i) ↔
      ∃ c ∈ kids p, a ∈ lab c := by
  constructor
  · rintro ⟨j,l,b,t⟩
    obtain ⟨c,m,g⟩ := h.2.1 j l b
    exact ⟨c,m,(g.at e).mp t⟩
  · rintro ⟨c,m,t⟩
    obtain ⟨j,l,b,g⟩ := h.2.2 _ m
    exact ⟨j,l,b,(g.at e).mpr t⟩

theorem box_absent (h : Real w n s (r+1) x p) (e : Matrix.At w i a) :
    (∃ j, j < n ∧ active n s (node n x j) ∧ ¬mark n s (node n x j) i) ↔
      ∃ c ∈ kids p, a ∉ lab c := by
  constructor
  · rintro ⟨j,l,b,t⟩
    obtain ⟨c,m,g⟩ := h.2.1 j l b
    exact ⟨c,m,mt (g.at e).mpr t⟩
  · rintro ⟨c,m,t⟩
    obtain ⟨j,l,b,g⟩ := h.2.2 _ m
    exact ⟨j,l,b,mt (g.at e).mp t⟩

theorem local_iff (h : Real w n s r x p) (e : Matrix.At w i a) (v : a.md ≤ r) :
    localAt w n s x i ↔ Local p a := by
  have lab' := h.at e
  obtain ⟨t,z⟩ := e
  cases a with
  | atom | bot => simp [Local,localAt,tagAt,z,Input.bits,lab']
  | conj a b | disj a b | impl a b =>
    simp only [Input.bits,List.cons_append,List.append_assoc] at z
    have d := child_at z
    have f : Matrix.At w (child i) a := ⟨_,d⟩
    have g : Matrix.At w (sibling w i) b := ⟨_,sibling_at d⟩
    simp [Local,localAt,tagAt,z,lab',h.at f,h.at g]
  | box a | dia a =>
    cases r with
    | zero => contradiction
    | succ r =>
      simp only [Input.bits,List.cons_append] at z
      have f : Matrix.At w (child i) a := ⟨_,child_at z⟩
      simp only [Local,localAt,tagAt,z,lab']
      simp [box_local h f,dia_local h f]

def Need (p : Code Nat) : Formula → Prop
 | impl a b => impl a b ∉ lab p
 | box a => box a ∉ lab p
 | _ => False

def Answer (p : Code Nat) : Formula → Prop
 | impl a b => a ∈ lab p ∧ b ∉ lab p
 | box a => ∃ c ∈ kids p, a ∉ lab c
 | _ => True

theorem demand_iff (h : Real w n s r x p) (e : Matrix.At w i a) :
    demand w n s x i ↔ Need p a := by
  have g := h.at e
  obtain ⟨t,z⟩ := e
  cases a <;> simp [demand,Need,tagAt,z,Input.bits,g]

theorem hit_iff (h : Real w n s r x p) (e : Matrix.At w i a) (v : a.md ≤ r) :
    hit w n s x i ↔ Answer p a := by
  obtain ⟨t,z⟩ := e
  cases a with
  | impl a b =>
    simp only [Input.bits,List.cons_append,List.append_assoc] at z
    have d := child_at z
    have f : Matrix.At w (child i) a := ⟨_,d⟩
    have g : Matrix.At w (sibling w i) b := ⟨_,sibling_at d⟩
    simp [Answer,hit,tagAt,z,h.at f,h.at g]
  | box a =>
    cases r with
    | zero => contradiction
    | succ r =>
      simp only [Input.bits,List.cons_append] at z
      have f : Matrix.At w (child i) a := ⟨_,child_at z⟩
      simp [Answer,hit,tagAt,z,box_absent h f]
  | _ => simp [Answer,hit,tagAt,z,Input.bits]

theorem request_iff :
    Request d A r u a ↔ (Need (hd u) a → ∃ v, Occ d A r v ∧ Up r u v ∧ Answer (hd v) a) := by
  cases a <;> simp [Request,Need,Answer]

theorem checks_iff {a b : Nat} :
    checks w n s a b ↔ ∀ l r, b ≤ l → l+r = b+a → checkLevel w n s l r := by
  induction a generalizing b with
  | zero =>
    exact ⟨fun g l r u e => by
      have : l = b := by omega
      have : r = 0 := by omega
      subst l r
      exact g,fun h => h b 0 (Nat.le_refl _) rfl⟩
  | succ a ih =>
    rw [checks,ih]
    constructor
    · rintro ⟨h,g⟩ l r t e
      by_cases q : l = b
      · have : r = a+1 := by omega
        subst l r; exact h
      · exact g l r (by omega) (by omega)
    · exact fun g => ⟨g b _ (Nat.le_refl _) rfl,fun l r t e => g l r (by omega) (by omega)⟩

theorem responses_iff {a b c : Nat} :
    responses w n d s c t a b ↔ ∀ l r, b ≤ l → l+r = b+a → answers w n d s c t l r := by
  induction a generalizing b with
  | zero =>
    exact ⟨fun g l r u e => by
      have : l = b := by omega
      have : r = 0 := by omega
      subst l r
      exact g,fun h => h b 0 (Nat.le_refl _) rfl⟩
  | succ a ih =>
    rw [responses,ih]
    constructor
    · rintro ⟨h,g⟩ l r t e
      by_cases q : l = b
      · have : r = a+1 := by omega
        subst l r; exact h
      · exact g l r (by omega) (by omega)
    · exact fun g => ⟨g b _ (Nat.le_refl _) rfl,fun l r t e => g l r (by omega) (by omega)⟩

end IK.Arena
