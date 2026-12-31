import IK.RankMap
namespace IK.Rank
open Tile F Select IPC Carry
variable {m d i j : Nat} {M : Model A} {x : M.W} {l : Jobs}

def sealZero (m : Nat) := all 0 (each (List.range m) (fun i =>
  disj (atom (.pub (.bit i false))) (atom (.pub (.bit i true)))))

theorem sealed_iff : M.sat (sealZero m) x ↔ Total m 0 M x := by
  rw [sealZero,all_iff]
  constructor
  · intro h d g y e t
    obtain rfl : d = 0 := by omega
    have q (i) : ∃ v, i < m → M.V (.pub (.bit i v)) y := by
      by_cases a : i < m
      · rcases each_sat.mp (h y e t) i (List.mem_range.mpr a) with b|b
        · exact ⟨false,fun _ => b⟩
        · exact ⟨true,fun _ => b⟩
      · exact ⟨false,fun b => (a b).elim⟩
    obtain ⟨f,u⟩ := Classical.skolem.mp q
    obtain ⟨i,a,b⟩ := Double.put_bits f m
    refine ⟨i,a,each_sat.mpr ?_⟩
    intro k s
    rw [b k (List.mem_range.mp s)]; exact u _ (List.mem_range.mp s)
  · intro h y e t
    obtain ⟨i,_,u⟩ := h 0 (Nat.le_refl _) y e t
    rw [addr,each_sat] at u
    apply each_sat.mpr
    intro k a
    have v := u k a
    cases b : i.testBit k
    · rw [b] at v; exact .inl v
    · rw [b] at v; exact .inr v

abbrev S (m) := Sym A (m+m)
def baseCmp (m) (s : Bool) : F (S m) :=
  each (List.range m) fun k =>
    disj (conj (literal m s k false) (atom (.data (.pub (.bit k false)))))
      (conj (literal m s k true) (atom (.data (.pub (.bit k true)))))
def gate (m : Nat) : Tag → Cond
 | .any => .yes
 | .first => Cond.constBits false false m
 | .last => Cond.constBits false true m
 | .step => Cond.inc m
def say (m : Nat) (a : Job) : F (S m) :=
  inst (fun p => atom (.data p)) (baseCmp m) a
def zero (m) (l : Jobs) := each l fun a => impl (Cond.emitC m (gate m a.1)) (say m a)

theorem cmp_cost (m b) : Cost (baseCmp m b) (12*m+3) := by
  apply Cost.up (Cost.allOf (List.range m) (fun k _ =>
    ((Cond.lit_cost b k false).both (Cost.lit _)).either
    ((Cond.lit_cost b k true).both (Cost.lit _))))
  rw [List.length_range]; omega

theorem zero_pure (q : Pure l) (m) : (zero m l).md = 0 := by
  apply each_pure
  intro a t
  rw [md,(Cond.amount _).1]
  have z : (say m a).md = 0 := by
    apply sub_pure _ _ (q a t)
    rintro (p|b)
    · rfl
    · exact (cmp_cost _ _).1
  rw [z]; rfl

abbrev eval (M : Model A) (m i j) := atWord M (pack m i j) (m+m)
theorem read_cmp (b) (p : i < size m) (q : j < size m) :
    (eval M m i j).sat (baseCmp m b) x ↔ M.sat (addr m 0 (Tile.addr b i j)) x := by
  rw [baseCmp,addr,each_sat,each_sat]
  refine forall_congr' fun k => imp_congr Iff.rfl ?_
  simp only [eval,Model.sat]
  rw [bit_read M x p q,bit_read M x p q]
  cases (Tile.addr b i j).testBit k <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
    false_and,true_and,or_false,false_or] <;> exact Iff.rfl

theorem gate_read (h : 0 < m) (p : i < size m) (q : j < size m) (t : Tag) :
    Cond.holds i j (gate m t) ↔ need (size m) i t ∧ (t = .step → j = i+1) := by
  cases t with
  | any => simp [gate,Cond.holds,need]
  | first | last => simp [gate,Cond.const_iff _ _ p q,Tile.addr,need]
  | step => simp [gate,Cond.inc_iff h p q,need]; omega

theorem read_say (p : i < size m) (q : j < size m) (a : Job) (z : a.2.md = 0)
    (u : a.1 = .step → j = i+1) :
    (eval M m i j).sat (say m a) x ↔ M.sat (ext m 0 i a) x := by
  let s : Span (eval M m i j) M :=
    ⟨Eq,by rintro x _ t rfl e; exact ⟨t,rfl,e⟩,by rintro x _ t rfl e; exact ⟨t,rfl,e⟩⟩
  apply s.subst _ _ _ z _ (show s.rel x x from rfl)
  intro v w e
  change v = w at e; subst v
  rintro (c|b) _
  · exact Iff.rfl
  · have r := read_cmp (M:=M) (x:=w) (decide (a.1 = .step) && b) p q
    by_cases f : a.1 = .step
    · rw [u f] at r ⊢; exact r
    · simp [f,Tile.addr,inp,Sum.elim] at r ⊢; exact r

theorem zero_iff (h : 0 < m) (t : Pure l) :
    (∀ w, w < 2^(m+m) → (atWord M w (m+m)).sat (zero m l) x) ↔ All m 0 l M x := by
  constructor
  · intro g i p a k r
    change i < size m at p
    have e : ∃ j, j < size m ∧ (a.1 = .step → j = i+1) := by
      by_cases v : a.1 = .step
      · rw [v] at r; exact ⟨i+1,r,fun _ => rfl⟩
      · exact ⟨0,pos _,fun z => (v z).elim⟩
    obtain ⟨j,q,b⟩ := e
    have u := each_sat.mp (g _ (packed p q)) a k
    exact (read_say p q a (t a k) b).mp (u x (M.refl _)
      ((Cond.read M x p q _).mpr ((gate_read h p q _).mpr ⟨r,b⟩)))
  · intro g w a
    obtain ⟨p,q⟩ := halves a
    rw [← unpack m w]
    apply each_sat.mpr
    intro b k y e u
    obtain ⟨r,z⟩ := (gate_read h p q _).mp ((Cond.read M y p q _).mp u)
    exact (read_say p q b (t b k) z).mpr (M.persist _ e (g _ p b k r))
end IK.Rank
