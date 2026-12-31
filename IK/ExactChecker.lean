import IK.ExactMachine
namespace IK.Exact.Witness
open F Select Round World P
variable {n i j : Nat} {p q : Place} {x y : World n} {a : C n i}

theorem expose_ok (x : World n) (f : Flag) : atP x (expose f) :=
  fun _ _ h => Or.inr ⟨_,rfl,.inl h⟩

theorem flag_unique (x : World n) (i) :
    (label x (.bit (.m i false)) → label x (.bit (.m i true)) → False) ∧
    (label x (.bit (.g i false)) → label x (.bit (.g i true)) → False) := by
  cases x <;> simp [label,tags,info] <;> intros <;> simp_all

theorem flags_ok (x : World n) : atP x (flags n) := by
  refine ⟨expose_ok _ _,every.mpr ?_⟩
  intro i _
  exact ⟨every.mpr (fun _ _ => ⟨expose_ok _ _,expose_ok _ _⟩),
    (fun y _ h => (flag_unique y i).1 h.1 h.2),
    fun y _ h => (flag_unique y i).2 h.1 h.2⟩

theorem picks_ok (hn : 0 < n) (x : World n) : atP x (picks n) := by
  apply every.mpr; intro h _
  refine ⟨?_,every.mpr ?_⟩
  · intro y _ t
    cases y with
    | chk => exact False.elim t.1
    | mac i p =>
      rcases t.2 with z|z
      · exact .inl (.inl z)
      · exact .inr (every.mpr (fun v _ => mac_choice p v hn (.inl z)))
  · intro j e y _ t
    cases y with
    | mac => exact False.elim t
    | chk a p =>
      have u : h = a.h ∧ j = a.j := t
      have := List.mem_range.mp e
      apply every.mpr; intro v _
      rw [u.1]
      exact chk_choice _ v (by omega) (by omega)

theorem realPair (h : i < last n) (j) (e : j < 2^n) :
    ∃ c, Binary.ok (letter n i j) c ∧
      (j+1 < 2^n → c = letter n i (j+1)) ∧
      (j = 0 → Binary.lead (letter n i j)) ∧
      (j = 2^n-1 → Binary.ends (letter n i j)) := by
  have t : i+1 < 2^(2^n) := by unfold last at h; omega
  have u := (Binary.increment (Nat.two_pow_pos _) (show i < 2^(2^n) by omega) t).mpr rfl
  have l (k) : letter n i k = Binary.pairAt i (i+1) k := by
    unfold letter; rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  simp only [l]
  refine ⟨if j+1 < 2^n then Binary.pairAt i (i+1) (j+1) else (false,false),
    ?_,fun m => if_pos m,?_,?_⟩
  · split
    · exact u.2.1 j (by assumption)
    · have r : j = 2^n-1 := by omega
      rw [r,Binary.ok,if_neg u.2.2]
  · rintro rfl; exact u.1
  · rintro rfl; exact u.2.2

theorem showPairs {f : Pair → Bool} {b c} (z : Binary.ok b c) (u : f b = true)
    (d : label x (.showPair b c)) : atP x (pairs f) := by
  apply P.some.mpr; refine ⟨b,contains _,P.some.mpr ⟨c,contains _,?_⟩⟩
  rw [if_pos (Bool.and_eq_true _ _ |>.mpr ⟨(ok_iff ..).mpr z,u⟩)]
  exact d

theorem solid_start (t : atP (chk a p) (solid n false)) : addr n a.w = 0 := by
  apply Binary.bit_eq (addr_lt ..) (Nat.two_pow_pos _)
  intro k hk; rw [addr_bit _ hk,Nat.zero_testBit]
  exact (every.mp t k (List.mem_range.mpr hk)).2.2
theorem solid_end (t : atP (chk a p) (solid n true)) : addr n a.w = 2^n-1 := by
  have := Nat.two_pow_pos n
  apply Binary.bit_eq (addr_lt ..) (by omega)
  intro k hk; rw [addr_bit _ hk,Nat.testBit_two_pow_sub_one,decide_eq_true hk]
  exact (every.mp t k (List.mem_range.mpr hk)).2.2

theorem checker_ok (x : World n) : atP x (checker n) := by
  apply every.mpr; intro h _ y _ m
  cases y with
  | mac => exact False.elim m
  | @chk i a p =>
    by_cases r : a.real = true
    · obtain ⟨c,z,u,v,w⟩ := realPair (a.sound r).2.2 _ (addr_lt n a.w)
      have d (p : Place) : label (chk a p) (.showPair (letter n i (addr n a.w)) c) :=
        fun _ => ⟨rfl,u⟩
      refine ⟨showPairs z rfl (d p),?_,?_⟩
      · intro y l s
        cases l with | chk => exact showPairs z ((start_iff _).mpr (v (solid_start s))) (d _)
      · intro y l s
        cases l with | chk => exact showPairs z ((end_iff _).mpr (w (solid_end s))) (d _)
    · have d (p : Place) : label (chk a p) (.showPair (false,true) (false,false)) :=
        fun e => (r e).elim
      have z : Binary.ok (false,true) (false,false) := rfl
      refine ⟨showPairs z rfl (d p),?_,?_⟩
      · intro y l s; cases l with | chk => exact showPairs z rfl (d _)
      · intro y l s; cases l with | chk => exact showPairs z rfl (d _)

theorem read_correct (hn : 0 < n) {h : Bool} (ph : p.mode = 2 ∨ h = phase i)
    {b c k} (u : listed (mac (n:=n) i p) (arg n (.read h b c k))) :
    label (mac (n:=n) i p) (.val (if k then c else b)) := by
  obtain ⟨y,e,w⟩ := noFake (by simp) u
  cases e with
  | next | loop => exact False.elim w.1
  | @start _ _ a g =>
    obtain ⟨⟨d,l⟩,s,t,f,v⟩ := (read_spec hn).mp w
    rcases ph with ph|ph
    · exact .inl ph
    have r : p.mode = 2 ∨ a.real = true := by
      rcases g with ⟨w,_⟩|⟨_,_,⟨_,r⟩|⟨e,_,⟨_,z,_⟩|⟨_,_,z⟩⟩⟩
      · exact .inl (w.resolve_right (fun k => k.2 (d.symm.trans ph)))
      · exact .inr r
      · have := a.below; omega
      · omega
    rcases r with r|r
    · exact .inl r
    refine .inr ⟨f,?_⟩
    have m := addr_lt n p.word
    rw [v] at m ⊢
    cases k
    · exact (s r).1
    · exact (s r).2 m

theorem readout_ok (hn : 0 < n) (x : World n) : atP x readout := by
  apply every.mpr; intro h _ y _ t
  cases y with
  | chk => exact False.elim t.1
  | mac i p =>
    apply every.mpr; intro b _
    apply every.mpr; intro c _
    split
    case isFalse => exact (model n).always
    apply every.mpr; intro k _ y l u
    cases l with
    | mac _ e =>
      have g := label_up (n:=n) (d:=.phase h) (Le.mac i e) t.2.1
      have w := read_correct hn g u
      exact ⟨.inr w,.inr w⟩

theorem runs (hn : 0 < n) (x : World n) : atP x (program n) :=
  ⟨flags_ok _,transition_ok _,samples_ok hn _,relay_ok _,picks_ok hn _,checker_ok _,readout_ok hn _⟩
end IK.Exact.Witness
