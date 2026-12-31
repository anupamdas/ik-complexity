import IK.RankBasic
namespace IK.Rank
open Tile F Select IPC Carry
variable {α β γ : Type} {M : Model α} {N : Model β} {x : M.W} {y : N.W}
structure Span (M : Model α) (N : Model β) where
  rel : M.W → N.W → Prop
  forth : ∀ {x y u}, rel x y → M.le x u → ∃ v, rel u v ∧ N.le y v
  back : ∀ {x y v}, rel x y → N.le y v → ∃ u, rel u v ∧ M.le x u

def vars : F α → List α
 | .atom a => [a]
 | .bot => []
 | .conj a b | .disj a b | .impl a b => vars a ++ vars b
 | .box a | .dia a => vars a

theorem Span.subst (s : Span M N) (f : γ → F α) (g : γ → F β) (a : F γ) (p : a.md = 0)
    (e : ∀ u v, s.rel u v → ∀ i ∈ vars a, M.sat (f i) u ↔ N.sat (g i) v) (r : s.rel x y) :
    M.sat (sub f a) x ↔ N.sat (sub g a) y := by
  induction a generalizing x y with
  | atom a => exact e x y r a List.mem_cons_self
  | bot => exact Iff.rfl
  | box | dia => simp [md] at p
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [md] at p
    have left {u v} (h : s.rel u v) :=
      i (by omega) (fun u v t _ z => e u v t _ (List.mem_append.mpr (.inl z))) h
    have right {u v} (h : s.rel u v) :=
      j (by omega) (fun u v t _ z => e u v t _ (List.mem_append.mpr (.inr z))) h
    first
    | exact and_congr (left r) (right r)
    | exact or_congr (left r) (right r)
    | constructor
      · intro t v h q
        obtain ⟨u,z,b⟩ := s.back r h
        exact (right z).mp (t u b ((left z).mpr q))
      · intro t u h q
        obtain ⟨v,z,b⟩ := s.forth r h
        exact (right z).mpr (t v b ((left z).mp q))

theorem sub_id (a : F α) : sub atom a = a := by induction a <;> simp [sub, *]
def names (m : Nat) : Nat → List A
 | 0 => [.pub (.slot 0),.pub (.dead 0)] ++
    (List.range m).map (fun i => .pub (.bit i false)) ++
    (List.range m).map (fun i => .pub (.bit i true))
 | d+1 => [.pub (.slot (d+1)),.pub (.dead (d+1)),.pub (.pay d false),.pub (.pay d true)] ++ names m d
def letter : T → A
 | .inl a => a
 | .inr _ => .pub (.slot 0)
def stock (m d : Nat) (l : Jobs) := names m d ++ l.flatMap (fun j => (vars j.2).map letter)

variable {m d i : Nat} {l : Jobs}
theorem in_names {r : Nat} (a : r ≤ d) : names m r ⊆ names m d := by
  induction a with
  | refl => exact fun _ h => h
  | step h ih => exact fun _ b => List.mem_append.mpr (.inr (ih b))

theorem slot_mem (m r) : A.pub (.slot r) ∈ names m r ∧ A.pub (.dead r) ∈ names m r := by
  cases r <;> simp [names]

theorem addr_vars (m d i) : vars (addr m d i) ⊆ names m d := by
  have v {l : List Nat} (f : Nat → F A) (s : List A) (u : ∀ k ∈ l, vars (f k) ⊆ s) :
      vars (each l f) ⊆ s := by
    induction l with
    | nil => simp [each,meet,top,vars]
    | cons k l ih =>
      intro p b
      rcases List.mem_append.mp (show p ∈ vars (f k) ++ vars (each l f) from b) with a|a
      · exact u k List.mem_cons_self a
      · exact ih (fun _ z => u _ (List.mem_cons_of_mem _ z)) a
  induction d generalizing i with
  | zero =>
    rw [addr]; apply v
    intro k b; cases i.testBit k <;> simp [vars,names,List.mem_range.mp b]
  | succ d ih =>
    rw [addr]; apply v
    intro k _ u h
    have ⟨s,t⟩ := slot_mem m d
    simp only [on,Samples.allOf,I,Z,P,vars,List.mem_append,List.mem_singleton] at h
    rcases h with (rfl|a)|(rfl|rfl)
    · exact in_names (Nat.le_succ _) s
    · exact in_names (Nat.le_succ _) (ih _ a)
    · exact in_names (Nat.le_succ _) t
    · cases i.testBit k <;> simp [names]

theorem ext_vars {j} (a : j ∈ l) : vars (ext m d i j) ⊆ stock m d l := by
  have aux (f : T → F A) (b : F T) (u : ∀ p ∈ vars b, vars (f p) ⊆ stock m d l) :
      vars (sub f b) ⊆ stock m d l := by
    induction b with
    | atom => exact u _ List.mem_cons_self
    | bot => simp [sub,vars]
    | box _ h | dia _ h => exact h u
    | conj _ _ h g | disj _ _ h g | impl _ _ h g =>
      intro p t
      simp only [sub,vars,List.mem_append] at t
      exact t.elim (fun t => h (fun _ e => u _ (List.mem_append.mpr (.inl e))) t)
        (fun t => g (fun _ e => u _ (List.mem_append.mpr (.inr e))) t)
  apply aux
  rintro (p|b) t q h
  · have e := List.mem_singleton.mp (show q ∈ [p] from h)
    subst q
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j,a,List.mem_map.mpr ⟨.inl p,t,rfl⟩⟩))
  · exact List.mem_append.mpr (.inl (addr_vars _ _ _ h))

variable {B C : Model A} {u : B.W} {v : C.W}
def Respects (s : Span B C) (l : List A) :=
  ∀ x y, s.rel x y → ∀ p ∈ l, B.V p x ↔ C.V p y
theorem Span.preserve (s : Span B C) {a : F A} {z : List A} (t : Respects s z)
    (r : s.rel u v) (q : a.md = 0) (f : vars a ⊆ z) : B.sat a u ↔ C.sat a v := by
  simpa only [sub_id] using s.subst atom atom a q (fun _ _ g _ b => t _ _ g _ (f b)) r

theorem Span.totals (s : Span B C) (t : Respects s (names m d)) (r : s.rel u v)
    (q : Total m d C v) : Total m d B u := by
  intro k a x e h
  obtain ⟨y,g,b⟩ := s.forth r e
  have ⟨w,z⟩ := slot_mem m k
  obtain ⟨i,j,f⟩ := q k a y b ⟨(t x y g _ (in_names a w)).mp h.1,
    mt (t x y g _ (in_names a z)).mpr h.2⟩
  exact ⟨i,j,(s.preserve t g (addr_pure _ _ _) (fun _ p => in_names a (addr_vars _ _ _ p))).mpr f⟩

theorem public_names {p : A} (t : p ∈ names m d) : up p = p := by
  induction d with
  | zero =>
    simp only [names,List.mem_append,List.mem_map,List.mem_cons,List.mem_nil_iff] at t
    rcases t with ((rfl|rfl|h)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩ <;> first | rfl | contradiction
  | succ d ih =>
    simp only [names,List.mem_append,List.mem_cons,List.mem_nil_iff] at t
    rcases t with (rfl|rfl|rfl|rfl|h)|a <;> first | rfl | contradiction | exact ih a

def ident (M : Model α) : Span M M where
  rel := Eq
  forth := by rintro x _ u rfl e; exact ⟨u,rfl,e⟩
  back := by rintro x _ v rfl e; exact ⟨v,rfl,e⟩
theorem addr_view (m d i) (B : Model A) (u : B.W) :
    B.sat (addr m d i) u ↔ (view B up).sat (addr m d i) u := by
  let s : Span B (view B up) :=
    ⟨Eq,by rintro x _ t rfl e; exact ⟨t,rfl,e⟩,by rintro x _ t rfl e; exact ⟨t,rfl,e⟩⟩
  apply s.preserve _ (show s.rel u u from rfl) (addr_pure _ _ _) (addr_vars ..)
  rintro x y e p t
  change x = y at e; subst y
  change B.V p x ↔ B.V (up p) x; rw [public_names t]

theorem total_view (h : Total m d B u) : Total m d (view B up) u := by
  intro r a y e t
  obtain ⟨i,b,j⟩ := h r a y e t
  exact ⟨i,b,(addr_view ..).mp j⟩
end IK.Rank
