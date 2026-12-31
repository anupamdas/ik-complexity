import IK.ProofCloseAppendices
import IK.RankBasic

/-! The precise choice f = bottom in Appendix B(i).
Relativise the star to the 2^n genuine addresses. The upper direction
uses the substitution of bottom, and the lower direction uses the
same histories in a model with no further points. -/
namespace IK.Few.Star
open F IPC Types Round Lifting Classical Rank
variable {n : Nat}

def erase : Label → Form
  | .final => bot
  | a => atom a

abbrev trim := Rank.sub erase
def image : Form → F Form
  | atom a => sharp (erase a)
  | a => atom (trim a)

theorem trimmed_sharp (a : Form) : sub image (sharp a) = sharp (trim a) := by
  induction a <;> simp [sharp,trim,sub,image, *]

theorem trimmed_rule (a : Form) :
    sub image (rule true a) = rule true (trim a) := by
  cases a with
  | atom a => cases a <;> rfl
  | box | dia => simp only [rule,ite_true,iffF,sub,trimmed_sharp]; rfl
  | _ => rfl

theorem trimmed_delta (l : List Form) :
    sub image (delta true l) = delta true (l.map trim) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change sub image (conj (rule true a) (delta true l)) =
      conj (rule true (trim a)) (delta true (l.map trim))
    rw [sub,trimmed_rule,ih]

theorem trimmed_theta (a : F Form) (r) : sub image (theta a r) = theta (sub image a) r := by
  induction r <;> simp [theta,top,sub, *]

theorem trimmed_subs (a : Form) : (trim a).subs = a.subs.map trim := by
  induction a with
  | atom a => cases a <;> rfl
  | _ => simp [trim,sub,subs, *]

def revertV (N : Model Form) : Model Form :=
  {N with
    V := fun a => N.sat (image a)
    mono := by intro a x y h; exact N.persist _ h}

theorem revertV_sat (N : Model Form) (a : F Form) (x : N.W) :
    N.sat (sub image a) x ↔ (revertV N).sat a x := by
  induction a generalizing x with
  | atom | bot => exact Iff.rfl
  | conj a b i j => exact and_congr (i _) (j _)
  | disj a b i j => exact or_congr (i _) (j _)
  | impl a b i j =>
    exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i y) (j y))
  | box a i =>
    exact forall_congr' fun _ => imp_congr Iff.rfl
      (forall_congr' fun y => imp_congr Iff.rfl (i y))
  | dia a i => exact exists_congr fun y => and_congr Iff.rfl (i y)

theorem weaker {a : Form} {r : Nat} (h : Succeeds true a.subs a r) :
    Succeeds true (trim a).subs (trim a) r := by
  intro N _ x
  have t := (revertV_sat N _ x).mpr (h (revertV N) trivial x)
  rw [test,sub,trimmed_theta,trimmed_delta,trimmed_sharp,← trimmed_subs] at t
  exact t

def small (n : Nat) : Frame where
  W := Option (Fin (2^n))
  le x y := x = none ∨ x = y
  refl _ := .inr rfl
  trans u v := u.elim Or.inl (by rintro rfl; exact v)

def value' (n j : Nat) (x : (small n).W) := value j (x.map Fin.val)
theorem value'_mono {x y : (small n).W} {j} (l : (small n).le x y) :
    value' n j x → value' n j y := by
  apply value_mono
  exact l.imp (fun e => by rw [e]; rfl) (congrArg _)

def color (n) : Point (small n) where
  v a x := match a with
    | atom (.raw i) | box (atom (.raw i)) | dia (atom (.raw i)) => value' n i x
    | atom (.out i b) => ∀ y, (small n).le x y → ¬ value' n (key i b) y
    | _ => False
  mono := by
    intro a x y l
    split
    all_goals first | exact value'_mono l | exact fun g z e => g z ((small n).trans l e) | exact id

def leaf (n w : Nat) : (small n).W := some ⟨w % 2^n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem access {w} (h : w < 2^n) (i : Nat) (b : Bool) :
    (color n).v (out i b) (leaf n w) ↔ w.testBit i = b := by
  constructor
  · intro j
    apply byContradiction
    intro u
    exact j _ ((small n).refl _) ⟨i,b,w,rfl,by simp [leaf,Nat.mod_eq_of_lt h],u⟩
  · intro e y l t
    have r := l.resolve_left (by simp [leaf])
    subst y
    have q : value (key i b) (some w) := by
      simpa [value',leaf,Nat.mod_eq_of_lt h] using t
    exact (read _ _ _).mpr e _ (star.refl _) q

def finiteStar (n : Nat) : Addresses n (G n) where
  K := small n
  root := none
  addr := leaf n
  high _ := False
  val := color n
  rootLow := id
  notRoot := by simp [leaf]
  addrLow := by simp
  above _ := .inl rfl
  complete := by
    rintro (_|v)
    · exact .inl rfl
    · exact .inr (.inr ⟨v.val,v.isLt,by simp [leaf,Nat.mod_eq_of_lt v.isLt]⟩)
  rising _ := id
  maximal w _ y l := .inl (l.resolve_left (by simp [leaf])).symm
  inj := by
    intro w h v k t
    simpa [leaf,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] using
      congrArg Fin.val (Option.some.inj t)
  correct := by
    intro x; apply each_at.mpr
    intro i _
    exact ⟨⟨fun _ _ => id,fun _ _ => id⟩,⟨fun _ _ => id,fun _ _ => id⟩⟩
  rootOut := by
    intro i h b j
    cases b
    · exact j (some ⟨2^i,Nat.lt_of_lt_of_le (show 2^i < 2^(i+1) by rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega) (Nat.pow_le_pow_right (by decide) h)⟩) (.inl rfl)
        ⟨i,false,2^i,rfl,rfl,by simp [Nat.testBit_two_pow]⟩
    · exact j (some ⟨0,Nat.two_pow_pos _⟩) (.inl rfl) ⟨i,true,0,rfl,rfl,by simp⟩
  read _ h i _ b := access h i b
  boxes _ _ := Iff.rfl
  diamonds _ _ := Iff.rfl

abbrev logAt (T : Log n) := (finiteStar n).atLog T

theorem same (T : Log n) (x : (small n).W) (a : Form) :
    holds (logAt T) (trim a) x ↔ holds (logAt T) a x := by
  induction a generalizing x with
  | atom a => cases a <;> exact Iff.rfl
  | bot => exact Iff.rfl
  | box a | dia a =>
    cases a with
    | atom a => cases a <;> exact Iff.rfl
    | _ => exact Iff.rfl
  | conj a b i j => exact and_congr (i _) (j _)
  | disj a b i j => exact or_congr (i _) (j _)
  | impl a b i j =>
    exact forall_congr' fun y => imp_congr Iff.rfl (imp_congr (i y) (j y))

def plain (n : Nat) := trim (formula n (G n))

theorem oldBox {a : Form} (u : box a ∈ (plain n).subs) :
    ∃ b, box b ∈ stock n (G n) ∧ trim b = a := by
  rw [plain,trimmed_subs] at u
  obtain ⟨b,t,q⟩ := List.mem_map.mp u
  cases b with
  | atom b => cases b <;> contradiction
  | box b => exact ⟨_,t,F.box.inj q⟩
  | _ => contradiction

theorem clean_trim {a : Form} (u : Clean a) : Clean (trim a) := by
  induction a with
  | atom a => cases a <;> trivial
  | bot => trivial
  | conj a b i j | impl a b i j => exact ⟨i u.1,j u.2⟩
  | box _ i => exact i u
  | _ => contradiction

theorem noDia {a b : Form} (u : Clean a) (h : dia b ∈ a.subs) : False := by
  induction a with
  | atom | bot => simp [subs] at h
  | box a i => exact i u (by simpa [subs] using h)
  | impl a b i j | conj a b i j =>
    simp [subs] at h
    exact h.elim (i u.1) (j u.2)
  | _ => contradiction

theorem simple (n) : Clean (plain n) := clean_trim (clean (cleanG n))

theorem paid (P : PI) (hn : 0 < n) (T : Log n) (r : Nat) (sz : T.used.length + r ≤ 2^n)
    (x : (small n).W) : Stage P (plain n).subs r (logAt T) x := by
  induction r generalizing T x with
  | zero => exact (logAt T).model.always
  | succ r ih =>
    refine ⟨ih T (by omega) x,(meet_sat ..).mpr ?_⟩
    intro f m
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    cases c with
    | box a =>
      obtain ⟨a,ma,rfl⟩ := oldBox u
      intro y _ v
      apply byContradiction
      intro q
      obtain ⟨w,b,g,j⟩ := (finiteStar n).witness T (guarded n) (by omega) ma
        (fun h => q ((same T y (box a)).mpr h))
      have e : Edge (plain n).subs (logAt T) (logAt (T.add w b)) y := by
        apply edge
        · intro z _ d g' t
          obtain ⟨d,k,rfl⟩ := oldBox g'
          obtain ⟨m,v⟩ := ((finiteStar n).extend T hn (guarded n) b g z).bx k ((same T z (box d)).mp t)
          exact ⟨(same _ _ d).mpr m,(same _ _ (box d)).mpr v⟩
        · exact fun _ _ _ l => (noDia (simple n) l).elim
      exact j ((same (T.add w b) y a).mp
        (e.use (ih (T.add w b) (by simp only [Log.add,List.length_cons]; omega) y) v))
    | dia a => exact (noDia (simple n) u).elim
    | _ => exact (logAt T).model.always

theorem first_plain (n) (hn : 0 < n) (r) : Succeeds true (plain n).subs (plain n) r ↔ 2^n ≤ r := by
  constructor
  · intro j
    have e := (unroll (Uniform.pitts _) true _ _ (md_sharp _) _).mpr j
    apply Nat.le_of_not_gt
    intro k
    let T : Log n := ⟨0,[0],.head _,by simp [Nat.two_pow_pos]⟩
    have t := e (logAt T).model none (paid _ hn T r (by change 1+r ≤ _; omega) none)
    have z := (same T none _).mp t
    exact z _ ((small n).refl _) ⟨(finiteStar n).facts T hn (guarded n) _,trivial⟩ rfl
  · intro t
    exact weaker ((exact_round (tests n) (addresses n) hn r).mpr t)

theorem sizes (a : Form) : (trim a).len = a.len ∧ (trim a).md = a.md := by
  induction a with
  | atom a => cases a <;> exact ⟨rfl,rfl⟩
  | _ => simp [trim,sub,len,md, *]

theorem precise (n) (hn : 0 < n) :
    ExactDelay n (plain n) ∧ Clean (plain n) ∧
      Types.ExactFirst (Uniform.pitts _) (plain n) (2^n) := by
  have t := first_plain n hn
  refine ⟨⟨(sizes _).2.trans (depth _ (guarded _)),?_,t⟩,simple n,
    exact_first (fun r => (unroll _ true _ _ (md_sharp _) r).trans (t r))⟩
  rw [plain,(sizes _).1]
  have u := length n (G n)
  have v := lengthG n
  omega

end IK.Few.Star

namespace IK.Few.Binary
open F Resource.Writer

/-- All cases of Appendix B with the first witness using bottom. -/
theorem paper_few (n : Nat) (h : 4 ≤ n) :
    (Delay n (number (Star.plain n)) ∧ Simple (number (Star.plain n))) ∧
    (∃ a b c d e f g : F Nat, Delay n a ∧ Names a [box b,box c,box d,box e,box f,box g]) ∧
    (∃ a b c d e f : F Nat, Delay n a ∧ Names a [box b,box c,box d,box e,dia f]) := by
  obtain ⟨u,v,_⟩ := Star.precise n (by omega)
  exact ⟨⟨delay u,clean v _⟩,(few n (by omega)).2⟩
end IK.Few.Binary
