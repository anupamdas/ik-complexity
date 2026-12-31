import IK.ResourceMaps
/-! Instrument one elimination test relative to a target generator.
The same probe works in both implementations. Strict Boolean scans pay
for every candidate, including candidates examined after a success. -/
namespace IK.Resource
open Profiles Diagram Probe
variable {α : Type} {S : List (F α)} {p q : Code α} {i d B : Nat}
  {l s : List (Code α)}

abbrev Feed (α : Type) := (Code α → Probe) → Probe
def Yields (E : Feed α) (A : Fam α) :=
  ∀ f, (E f).ans = true ↔ ∃ q, A q ∧ (f q).ans = true

/-- The factor 8 includes path and occurrence list cells, and child
and continuation links. A visit allocates one shared path cell per node. -/
def travel (d : Nat) (p : Code α) (f : List (Entry α) → Probe) :=
  let v := visit d p []
  hold (8*v.length+2) (f v)

variable [DecidableEq α]

def endpoint (a : F α) (p : Code α) : Probe :=
  match a with
  | .impl b c => both (bit p b) (neg (bit p c))
  | .box b => some (kids p) fun q => neg (bit q b)
  | _ => atom false

def target (d i : Nat) (s : List (Code α)) (a : F α) (q : Code α) :=
  travel d q fun v => some v fun z => thenDo (decide (i = z.1))
    (fun _ => both (up i s z.2) (endpoint a (hd z.2)))

def skip (p : Code α) (a : F α) : Probe :=
  match a with
  | .impl _ _ | .box _ => bit p a
  | _ => atom true

def ask (d : Nat) (E : Feed α) (z : Entry α) (a : F α) :=
  alt (skip (hd z.2) a) (E (target d z.1 z.2 a))

def checkAt (d : Nat) (E : Feed α) (z : Entry α) (a : F α) :=
  alt (atom (decide (¬a.md ≤ z.1))) (both (localCheck (hd z.2) a) (ask d E z a))

def test (S : List (F α)) (d : Nat) (E : Feed α) (p : Code α) :=
  travel d p fun v => every v fun z => every S (checkAt d E z)

variable {A : Fam α} {E : Feed α}

theorem target_spec (a : F α) (u : Yields E A) :
    (E (target d i s a)).ans = true ↔
      ∃ t, Occ d A i t ∧ Up i s t ∧ (endpoint a (hd t)).ans = true := by
  rw [u]
  simp only [target,travel,ans_hold,ans_some,ans_then,Bool.and_eq_true,decide_eq_true_eq,
    ans_both,up_spec]
  constructor
  · rintro ⟨q,h,⟨j,t⟩,m,e,b⟩
    change i = j at e
    subst j
    have occ : Occ d A i t := occ_mono
      (fun r k => by change r = q at k; subst r; exact h) (visit_iff.mp m)
    exact ⟨t,occ,b⟩
  · rintro ⟨t,w,z⟩
    obtain ⟨q,m,j⟩ := single w
    exact ⟨q,m,(i,t),visit_complete j,rfl,z⟩

theorem ask_spec (a : F α) (z : Entry α) (u : Yields E A) :
    (ask d E z a).ans = true ↔ Request d A z.1 z.2 a := by
  have g (P Q : Prop) : (P ∨ Q) ↔ (¬P → Q) :=
    ⟨fun h => h.resolve_left,fun h => (Classical.em P).elim Or.inl (fun t => .inr (h t))⟩
  rw [ask,ans_alt,Bool.or_eq_true,target_spec a u]
  cases a <;> simp only [skip,Request,endpoint,bit,ans_atom,ans_both,Bool.and_eq_true,ans_neg,
     Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq,ans_some] <;> first | exact g _ _ | simp

theorem test_spec (u : Yields E A) :
    (test S d E p).ans = true ↔ passes S d A p := by
  have g (P Q : Prop) : (¬P ∨ Q) ↔ (P → Q) :=
    ⟨fun h t => h.resolve_left (fun f => f t),fun h => (Classical.em P).elim (fun t => .inr (h t)) Or.inl⟩
  simp only [test,travel,ans_hold,ans_every,checkAt,ans_alt,Bool.or_eq_true,ans_atom,
    decide_eq_true_eq,g,ans_both,Bool.and_eq_true,local_spec,ask_spec _ _ u]
  exact ⟨fun h i s o => h (i,s) (visit_complete o),fun h z m => h _ _ (visit_iff.mp m)⟩

def atWork (B : Nat) := B*rootWork B+3*B+10
def goalWork (B : Nat) := B*(atWork B+1)+1+(8*B+2)

theorem endpoint_bound (a : F α) (e : (kids q).length ≤ B) :
    (endpoint a q).load ≤ 3*B+4 := by
  cases a with
  | box b =>
    have t : (some (kids q) fun x => neg (bit x b)).load ≤ B*(2+1)+1 :=
      Nat.le_trans (some_load (t:=2) (fun _ _ => by exact Nat.le_refl _)) (timed e _)
    rw [endpoint]; omega
  | _ => simp only [load,bit,atom,endpoint,both,neg]; omega

theorem target_bound (c : Cap S.length d B) (a : F α)
    {z} (m : z ∈ visit d p []) (r : Small S.length d p) (e : Small S.length d q) :
    (target d z.1 z.2 a q).load ≤ goalWork B := by
  let f (v : Entry α) := thenDo (decide (z.1 = v.1))
    (fun _ => both (up z.1 z.2 v.2) (endpoint a (hd v.2)))
  have cap (v) (l : v ∈ visit d q []) : (f v).load ≤ atWork B := by
    obtain ⟨ps,_,_,pu⟩ := path r m
    obtain ⟨qs,u,w,_⟩ := path e l
    have j := endpoint_bound a (u.kids_le (c.lower w))
    unfold f thenDo
    split
    · next eq =>
      have x := of_decide_eq_true eq
      rw [← x] at qs
      have g := up_load ps qs c
      have len := Nat.mul_le_mul_right (rootWork B) (show z.2.length ≤ B by
        have := c.depth; omega)
      simp only [load,both,atWork] at j g ⊢
      omega
    · simp [load,atom,atWork]
  have size : (visit d q []).length ≤ B := by rw [visit_length]; exact Nat.le_trans e.nodes_le c.count
  have h := Nat.le_trans (some_load cap) (timed size _)
  change (hold (8*(visit d q []).length+2) (some (visit d q []) f)).load ≤ _
  simp only [hold,load,goalWork] at h ⊢
  omega

def passTime (B : Nat) :=
  B*(B*(B*(goalWork B+1)+2*B+20)+2)+1+(8*B+2)

theorem pass_time (c : Cap S.length d B) (r : Small S.length d p)
    (len : l.length ≤ B) (v : ∀ q ∈ l, Small S.length d q) :
    (test S d (some l) p).ticks ≤ passTime B := by
  have size : (visit d p []).length ≤ B := by rw [visit_length]; exact Nat.le_trans r.nodes_le c.count
  have cap (z) (m : z ∈ visit d p []) (a) (_ : a ∈ S) :
      (checkAt d (some l) z a).ticks ≤ B*(goalWork B+1)+2*B+19 := by
    have t := Nat.le_trans (some_time (f:=target d z.1 z.2 a) (fun q g =>
      time (target_bound c a m r (v q g)))) (timed len _)
    obtain ⟨_,u,w,_⟩ := path r m
    have j := time (local_load a (u.kids_le (c.lower w)))
    have e : (skip (hd z.2) a).ticks = 1 := by cases a <;> rfl
    simp only [checkAt,ask,both,alt,atom,e]
    omega
  have t := Nat.le_trans (every_time (fun z m => Nat.le_trans (every_time (cap z m))
    (timed (show S.length ≤ B by have := c.width; omega) _))) (timed size _)
  simp only [test,travel,hold,passTime]
  exact Nat.add_le_add t (by omega)

theorem pass_space (c : Cap S.length d B) (r : Small S.length d p) {k : Nat}
    (v : ∀ f : Code α → Probe, (∀ q, Small S.length d q → (f q).load ≤ goalWork B) → (E f).peak ≤ k) :
    (test S d E p).peak ≤ k + 12*B + 20 := by
  have size : (visit d p []).length ≤ B := by rw [visit_length]; exact Nat.le_trans r.nodes_le c.count
  have cap (z) (m : z ∈ visit d p []) (a) (_ : a ∈ S) :
      (checkAt d E z a).peak ≤ k+2*B+14 := by
    have t := v (target d z.1 z.2 a) (fun _ => target_bound c a m r)
    obtain ⟨_,u,w,_⟩ := path r m
    have j := space (local_load a (u.kids_le (c.lower w)))
    have e : (skip (hd z.2) a).peak = 1 := by cases a <;> rfl
    simp only [checkAt,ask,both,alt,atom,e]
    omega
  have t := every_space (fun z m => every_space (cap z m))
  have := c.width
  simp only [test,travel,hold]; omega
end IK.Resource
