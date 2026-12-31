import IK.Paper
import IK.DistinctRounds
import IK.ProofCloseStar

/-!
Round budgets for arbitrary finite stocks, and the sharp
delay families in the appendices.
-/
namespace AuditStocks

open IK IK.F IK.IPC IK.Round IK.Stock IK.Types IK.Established

variable {α : Type} {S T : List (F α)} {a c : F α} {r : Nat}

/-- A stock closed under modal subformulas need not list ordinary subformulas. -/
theorem modal_subs (h : Closed S) (t : Scoped S a) : Included a.subs S := by
  intro c hc mc
  induction a with
  | atom p => exact (no_atom mc p hc).elim
  | bot => exact (no_bot mc hc).elim
  | box a ih =>
    rcases List.mem_cons.mp hc with rfl | m
    · exact t
    · exact ih (h.boxes t) m
  | dia a ih =>
    rcases List.mem_cons.mp hc with rfl | m
    · exact t
    · exact ih (h.diamonds t) m
  | conj a b i j | disj a b i j | impl a b i j =>
    rcases List.mem_cons.mp hc with rfl | m
    · contradiction
    · exact (List.mem_append.mp m).elim (i t.1) (j t.2)

theorem sub_depth (e : c ∈ a.subs) : c.md ≤ a.md := by
  induction a with
  | atom | bot => simp [subs] at e; exact e ▸ Nat.le_refl _
  | box a i | dia a i =>
    rcases List.mem_cons.mp e with rfl | u
    · exact Nat.le_refl _
    · exact Nat.le.step (i u)
  | conj a b i j | disj a b i j | impl a b i j =>
    rcases List.mem_cons.mp e with rfl | u
    · exact Nat.le_refl _
    · rcases List.mem_append.mp u with m | m
      · exact Nat.le_trans (i m) (Nat.le_max_left _ _)
      · exact Nat.le_trans (j m) (Nat.le_max_right _ _)

variable [DecidableEq α]

/-- At each budget the implication between stages only depends on the
modal entries. In particular duplicates and nonmodal entries are harmless. -/
theorem stage_inclusion (b : Bool) (g : Included S T) (k) :
    Ent (stage b T k) (stage b S k) := by
  apply (unrolling b T _ (E_md ..) k).mpr
  intro M _ _ y _ h
  exact theta_E _ k (shift b g M y k h)

/-- The validity criterion uses only the modal subformulas of the query. -/
theorem validity (h : Included a.subs S) :
    (Valid .k a ↔ Ent (stage false S a.md) (sharp a)) ∧
    (Valid .k4 a ↔ ∃ k, Ent (stage true S k) (sharp a)) := by
  have move (b : Bool) (k) : Ent (stage b a.subs k) (sharp a) →
      Ent (stage b S k) (sharp a) :=
    fun t M x p => t M x (stage_inclusion b h k M x p)
  refine ⟨⟨fun v => move false _ ((Established.cutoff (Nat.le_refl _)).mpr v),
    fun t => Round.sound ((atomized _ false S a _).mp t)⟩, ?_⟩
  constructor
  · intro v
    obtain ⟨k,t⟩ := (Established.eventual a).mp v
    exact ⟨k,move true k t⟩
  · rintro ⟨k,t⟩
    exact Round.sound ((atomized _ true S a k).mp t)

/-- IK plateau with the paper's closure hypothesis and depth measured on
modal entries only. This includes the empty stock with bound zero. -/
theorem ik_plateau (h : Closed S) (bound : ∀ a ∈ S, Modal a → a.md ≤ r) (k) :
    Ent (stage false S r) (stage false S k) := by
  let L := S.filter Distinct.isHead
  let T := L.flatMap F.subs
  have mem (a) : a ∈ L ↔ a ∈ S ∧ Modal a := by
    simp [L,Distinct.isHead_iff]
  have st : Included S T := fun a m v =>
    List.mem_flatMap.mpr ⟨a,(mem a).mpr ⟨m,v⟩,mem_subs a⟩
  have ts : Included T S := by
    intro x e v
    obtain ⟨a,u,w⟩ := List.mem_flatMap.mp e
    obtain ⟨m,q⟩ := (mem a).mp u
    have sc : Scoped S a := by cases a <;> first | exact m | contradiction
    exact modal_subs h sc x w v
  have cl : ∀ a ∈ T, a.subs ⊆ T := by
    intro a e y u
    obtain ⟨z,m,w⟩ := List.mem_flatMap.mp e
    exact List.mem_flatMap.mpr ⟨z,m,subs_nested w u⟩
  have bd : ∀ a ∈ T, a.md ≤ r := by
    intro a e
    obtain ⟨z,m,w⟩ := List.mem_flatMap.mp e
    obtain ⟨u,v⟩ := (mem z).mp m
    exact Nat.le_trans (sub_depth w) (bound z u v)
  intro M x p
  exact stage_inclusion false st k M x
    (Established.plateau cl bd k M x (stage_inclusion false ts r M x p))

/-- Each strict step below d is detected by the next shorter iterated box.
The stock here is precisely the list of distinct modal subformulas. -/
theorem sharp_plateau (d k : Nat) :
    let L := Distinct.heads (Round.iter d)
    Ent (stage false L k) (stage false L (k+1)) ↔ d ≤ k := by
  let L := Distinct.heads (Round.iter d)
  have incl : Included (Round.iter d).subs L :=
    fun z t m => (Distinct.inHeads _ _).mpr ⟨t,m⟩
  have inv : Included L (Round.iter d).subs :=
    fun z t _ => ((Distinct.inHeads _ _).mp t).1
  constructor
  · intro step
    apply Classical.byContradiction
    intro e
    have mem : Round.iter (k+1) ∈ (Round.iter d).subs := by
      have l : k+1 ≤ d := Nat.lt_of_not_ge e
      clear step incl inv L e
      induction l with
      | refl => exact mem_subs _
      | step _ i => exact List.mem_cons_of_mem _ i
    have reached : Ent (stage false L (k+1)) (sharp (Round.iter (k+1))) := by
      have t := (validity (a:=Round.iter (k+1)) (S:=L)
        (fun z m v => incl z (subs_nested mem m) v)).1.mp (Round.iter_true _)
      rwa [Round.iter_depth] at t
    have fail : ¬Succeeds false L (Round.iter (k+1)) k := by
      intro j
      have u := change_list _ _ _ inv j
      have v := u Round.chain trivial k k rfl (Round.iter_theta d k k (Nat.le_refl _))
      exact (Nat.not_succ_le_self k) ((Round.iter_name (k+1) k).mp v)
    exact fail ((atomized (Uniform.pitts _) false L _ k).mp
      (fun M x p => reached M x (step M x p)))
  · intro dk
    have cl : Closed (Round.iter d).subs := closed_subs _
    have bound : ∀ a ∈ (Round.iter d).subs, Modal a → a.md ≤ k := by
      intro a t _
      exact Nat.le_trans (sub_depth t) (by rwa [Round.iter_depth])
    intro M x p
    exact stage_inclusion false inv (k+1) M x
      (ik_plateau cl bound (k+1) M x (stage_inclusion false incl k M x p))

/-- The two bounds of Appendix A for the concrete interpolation algorithm.
The integer m counts distinct modal heads, regardless of the stored list. -/
theorem both_plateaus (S : List (F α)) (d : F α → Nat) (l D : Nat) (hd : 0 < D)
    (groups : ∀ a ∈ S, Modal a → 0 < d a ∧ d a ≤ D) :
    let m := (Shared.uniq (S.filter Distinct.isHead)).length
    let P := Uniform.pitts (F α)
    (Lifting.Lifts P S d l D (Lifting.anyGuard α) (Lifting.choiceF S) →
      Ent (stage true S (l+m*D)) (stage true S (l+m*D+1))) ∧
    (Lifting.Lifts P S d l D (Lifting.anyGuard α) (Lifting.noneGuard α) →
      Ent (stage true S (l+D)) (stage true S (l+D+1))) := by
  let H := Shared.uniq (S.filter Distinct.isHead)
  have mem (a) : a ∈ H ↔ a ∈ S ∧ Modal a := by
    simp [H,Shared.mem,Distinct.isHead_iff]
  have heads : Heads S H := fun a t v => (mem a).mpr ⟨t,v⟩
  exact ⟨fun g => Lifting.plateau g hd groups heads (fun a => (mem a).mp),
    fun g => Lifting.no_condition g hd groups⟩

/-- Appendix B, including f = bottom in the first case, also at n = 1,2,3. -/
theorem three_families (n : Nat) (h : 0 < n) :
    let a := Resource.Writer.number (Few.Star.plain n)
    (Few.Binary.Delay n a ∧ Few.Binary.Simple a) ∧
    (∃ a b c d e f g : F Nat, Few.Binary.Delay n a ∧
      Few.Binary.Names a [box b,box c,box d,box e,box f,box g]) ∧
    (∃ a b c d e f : F Nat, Few.Binary.Delay n a ∧
      Few.Binary.Names a [box b,box c,box d,box e,dia f]) := by
  obtain ⟨u,v,_⟩ := Few.Star.precise n h
  exact ⟨⟨Few.Binary.delay u,Few.Binary.clean v _⟩,(Few.Binary.few n h).2⟩

/-- Conjoin a tautology for each listed modal entry. -/
def augment (a : F α) : List (F α) → F α
  | [] => a
  | c :: l => if Distinct.isHead c then conj (impl c c) (augment a l) else augment a l

omit [DecidableEq α] in
theorem augment_subs (a : F α) (m : Modal c) (L : List (F α)) :
    c ∈ (augment a L).subs ↔ c ∈ a.subs ∨ ∃ b ∈ L, Modal b ∧ c ∈ b.subs := by
  induction L with
  | nil => simp [augment]
  | cons b l ih =>
    rw [augment]
    by_cases h : Modal b
    · rw [if_pos ((Distinct.isHead_iff b).mpr h),at_conj m,at_impl m,ih]
      simp [h,or_and_right,exists_or,or_assoc,or_left_comm,or_comm]
    · rw [if_neg (mt (Distinct.isHead_iff b).mp h),ih]
      simp [h,or_and_right,exists_or]

omit [DecidableEq α] in
theorem augment_sharp (a : F α) (L : List (F α)) (M : Model (F α)) (x : M.W) :
    M.sat (sharp (augment a L)) x ↔ M.sat (sharp a) x := by
  induction L with
  | nil => exact Iff.rfl
  | cons b l ih =>
    rw [augment]
    split
    · exact ⟨fun p => ih.mp p.2, fun p => ⟨fun _ _ => id,ih.mpr p⟩⟩
    · exact ih

/-- A larger explicit stock can be realised as the stock of one query.
The same augmented formula works at all budgets for either iteration. -/
theorem explicit_stock (h : Closed S) (t : Scoped S a) :
    (∀ c, Modal c → (c ∈ (augment a S).subs ↔ c ∈ S)) ∧
    ∀ b r, Ent (stage b S r) (sharp a) ↔
      Ent (stage b (augment a S).subs r) (sharp (augment a S)) := by
  have eq (z : F α) (m : Modal z) : z ∈ (augment a S).subs ↔ z ∈ S := by
    rw [augment_subs _ m]
    constructor
    · rintro (q|⟨c,u,v,q⟩)
      · exact modal_subs h t z q m
      · have sc : Scoped S c := by cases c <;> first | exact u | contradiction
        exact modal_subs h sc z q m
    · exact fun u => .inr ⟨z,u,m,mem_subs z⟩
  have f : Included S (augment a S).subs := fun z u m => (eq z m).mpr u
  have g : Included (augment a S).subs S := fun z u m => (eq z m).mp u
  refine ⟨eq,fun b k => ⟨?_,?_⟩⟩
  · intro j M x u
    exact (augment_sharp a S M x).mpr (j M x (stage_inclusion b f k M x u))
  · intro j M x u
    exact (augment_sharp a S M x).mp (j M x (stage_inclusion b g k M x u))


/-- The order on stages is preserved by either round operator. -/
theorem step {b : Bool} {i j : Nat} (h : Ent (stage b S i) (stage b S j)) :
    Ent (stage b S (i+1)) (stage b S (j+1)) := by
  let P := Uniform.pitts (F α)
  let K := fun k => gate b S (stage b S k)
  have z (k) : (K k).md = 0 := gate_md b S (E_md ..)
  have pass : Ent (K i) (K j) := by
    intro M x e
    exact ⟨e.1,(rename_sat M Sum.inr _ _).mpr
      (h (Y M) x ((rename_sat M Sum.inr _ _).mp e.2))⟩
  intro M x u
  refine ⟨h M x u.1,(meet_sat ..).mpr ?_⟩
  intro c v
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp v
  have old := E_get P b S (r:=i) u m
  cases a with
  | box a =>
    have reverse : Ent (P.univ (boxTest (K j) a)) (P.univ (boxTest (K i) a)) := by
      apply (P.adjU _ _ (boxTest_md (z i) a) (P.umd _ (boxTest_md (z j) a))).mpr
      intro N y t w l e
      exact (rename_sat N Sum.inr _ w).mpr
        (U_elim P (z j) a N w ((X N).persist _ l t) (pass N w e))
    exact fun y l p => old y l (reverse M y p)
  | dia a =>
    have forward : Ent (P.exis (diaTest (K i) a)) (P.exis (diaTest (K j) a)) := by
      apply (P.adjE _ _ (diaTest_md (z i) a) (P.emd _ (diaTest_md (z j) a))).mpr
      intro N y e
      exact V_intro P (z j) a N y (pass N y e.1) ((rename_sat N Sum.inr _ y).mp e.2)
    exact fun y l p => forward M y (old y l p)
  | _ => exact M.always

/-- At the first equality every eventual query already succeeds. -/
theorem permanent {b : Bool} (h : Ent (stage b S r) (stage b S (r+1))) (k : Nat) :
    Ent (stage b S r) (stage b S k) := by
  induction k with
  | zero => exact fun M _ _ => M.always
  | succ k ih => exact fun M x e => step ih M x (h M x e)

end AuditStocks
