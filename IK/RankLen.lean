import IK.RankGrid
namespace IK.Rank
open Tile F Select IPC Carry
variable {α β : Type}
def weight : Jobs → Nat
 | [] => 0
 | j::l => j.2.len+1+weight l
theorem inner_weight (d : Nat) : weight (inner d) = 794 := by
  have t : weight (inner 0) = 794 := by decide
  have u (d : Nat) (k) (a) : (ban d k a).2.len = (ban 0 k a).2.len := by
    simp [ban,pairBan,gameForm,play,raw,I,Z,mark,re_len,len]
  have v (l : List (Letter Bool × Letter Bool)) (k) : weight (l.map (ban d k)) = weight (l.map (ban 0 k)) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,weight,u d k a,ih]
  have add (l r) : weight (l++r) = weight l+weight r := by
    induction l with
    | nil => simp [weight]
    | cons a l ih => simp [weight,ih,Nat.add_assoc]
  have e (b : Nat) : weight (inner b) = 474+weight (firsts.map (ban b .first))+
      weight (follows.map (ban b .step)) := by
    simp only [inner,law,weight,add]
    simp [gameForm,uniform,play,raw,mark,I,Z,P,each,meet,joinF,excl,Play.forbid,Play.beginAt,
      Play.respond,Play.filled,Play.step,Play.goal,two,top,Samples.allOf,Samples.onLive,re_len,len]
    <;> omega
  rw [← t,e d,e 0,v,v]
theorem var_bound (a : F α) : (vars a).length ≤ a.len := by
  induction a <;> simp only [vars,len,List.length_append,List.length_nil,List.length_cons] <;> omega

theorem sub_bound (f : α → F β) (k : Nat) (p : 0 < k) (t : ∀ i, (f i).len ≤ k) (a) :
    (sub f a).len ≤ k*a.len := by
  induction a with
  | atom b => simpa [sub,len] using t b
  | _ => simp only [sub,len,Nat.mul_add,Nat.mul_one]; omega

theorem stock_len (m d : Nat) (l : Jobs) :
    (stock m d l).length ≤ 2*m+2+4*d+weight l := by
  have e (i) : (names m i).length = 2*m+2+4*i := by
    induction i with
    | zero => simp [names]; omega
    | succ i ih => simp [names,ih]; omega
  have r : (l.flatMap (fun j => (vars j.2).map letter)).length ≤ weight l := by
    induction l with
    | nil => simp [weight]
    | cons j l ih =>
      have := var_bound j.2
      simp only [List.flatMap_cons,List.length_append,List.length_map,weight]; omega
  rw [stock,List.length_append,e]; omega

theorem zero_len (m) (l) : (zero m l).len ≤ (61*m+36)*weight l+3 := by
  induction l with
  | nil => simp [zero,each,meet,top,len,weight]
  | cons a l ih =>
    have g : (Cond.emitC (α:=A) m (gate m a.1)).len ≤ 48*m+30 := by
      apply Nat.le_trans (Cond.amount _).2
      cases a.1 with
      | any => simp [gate,Cond.units]
      | first | last => exact Nat.le_trans (Cond.amount_const ..) (by omega)
      | step => exact Cond.amount_inc _
    have t : (say m a).len ≤ (61*m+36)*a.2.len := by
      apply sub_bound _ _ (by omega)
      rintro (_|b)
      · change 1 ≤ _; omega
      · exact Nat.le_trans (cmp_cost ..).2 (by omega)
    change 1+(1+_+_)+(zero m l).len ≤ _
    rw [weight,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega

theorem scale (m d : Nat) (l : Jobs) :
    (check m d l).len ≤ (2*m+60)*weight l+200 := by
  have tr (f b) : (track f b).len ≤ 9 := by
    have e := Cost.anyOf (f:=V) (Double.alphabet4.filter fun p => f p == b) (i:=1)
      (fun _ _ => Cost.lit _)
    apply Nat.le_trans e.2
    have t := List.length_filter_le (fun p => f p == b) Double.alphabet4
    have a : Double.alphabet4.length = 4 := rfl
    omega
  have si (b : Bool) : (same d b).len ≤ 33 := by
    have := tr (if b then next else Prod.fst) true
    have := tr (if b then next else Prod.fst) false
    simp only [same,Samples.matchBits,Samples.onLive,Samples.allOf,I,Z,P,top,len]
    omega
  have la : (last m d).len ≤ 2*m+9 := by
    cases d with
    | zero =>
      have u := Cost.allOf (List.range m) (fun k _ => Cost.lit (A.pub (.bit k ((size m-1).testBit k))))
      rw [last,addr]; exact Nat.le_trans u.2 (by rw [List.length_range]; omega)
    | succ d => simp [last,all,on,I,Z,P,Samples.allOf,top,len]
  have qa (t : Tag) : (qual m d t).len ≤ 2*m+26 := by
    have := tr Prod.fst false; have := tr Prod.fst true; have := tr out false
    cases t <;> simp only [qual,all,on,Samples.allOf,I,Z,top,len] <;> omega
  have init : (gated top (uniqueV d)).len ≤ 196 := by
    have u (a) : (each Double.alphabet4 fun b =>
        if a = b then (top : F A) else impl (conj (V a) (V b)) (Z d)).len ≤ 27 := by
      apply Nat.le_trans (Cost.allOf Double.alphabet4 (i:=5) ?_).2 (by decide)
      intro b _
      split <;> exact ⟨rfl,by simp [V,mark,Z,top,len]⟩
    have r (k : List (Letter Bool)) : (each k fun a => each Double.alphabet4 fun b =>
        if a = b then (top : F A) else impl (conj (V a) (V b)) (Z d)).len ≤ 28*k.length+3 := by
      induction k with
      | nil => exact Nat.le_refl _
      | cons a t ih =>
        have := u a
        simp only [each,List.map_cons,meet,len,List.length_cons] at *; omega
    have e := r Double.alphabet4
    have t : Double.alphabet4.length = 4 := rfl
    simp only [gated,uniqueV,all,on,Samples.allOf,I,Z,mark,top,len] at e ⊢
    omega
  have rest : (each l fun j => gated (qual m d j.1) (inside d j)).len ≤
      (2*m+60)*weight l+3 := by
    induction l with
    | nil => simp [each,meet,top,len,weight]
    | cons j l ih =>
      have b : (inside d j).len ≤ (2*m+60)*j.2.len := by
        apply sub_bound _ _ (by omega)
        rintro (a|b)
        · change 1 ≤ _; omega
        · exact Nat.le_trans (si _) (by omega)
      have := qa j.1
      simp only [each,List.map_cons,meet,len,gated,mark,weight,Nat.mul_add,Nat.mul_one] at ih ⊢
      omega
  rw [check,len]; omega

theorem sync_bound (m d l) :
    (syn m d l).md ≤ 1 ∧ (syn m d l).len ≤ 10*(2*m+2+4*d+weight l)+3 := by
  have aux (l : List A) : (each l copyRule).md ≤ 1 ∧ (each l copyRule).len = 10*l.length+3 := by
    induction l with
    | nil => exact ⟨by decide,rfl⟩
    | cons p l ih =>
      change max 1 (each l copyRule).md ≤ 1 ∧ 1+9+(each l copyRule).len = _
      rw [List.length_cons]; omega
  obtain ⟨u,v⟩ := aux (stock m d l)
  have := stock_len m d l
  exact ⟨u,by rw [syn,v]; omega⟩

theorem seal_cost (m) : Cost (sealZero m) (4*m+11) := by
  let f := fun i => disj (atom (A.pub (.bit i false))) (atom (.pub (.bit i true)))
  have g : Cost (each (List.range m) f) (m*4+3) := by
    simpa only [List.length_range] using
      Cost.allOf (f:=f) (i:=3) (List.range m) (fun _ _ => ⟨rfl,Nat.le_refl _⟩)
  exact (((Cost.lit _).both Cost.tt).arr ((Cost.lit _).either g)).up (by omega)

def bound (m d : Nat) := (d+1)*(600000*m+400000+40*d)
theorem compiled_rank (m d : Nat) : (compile m d (inner d) start).md = d+1 ∧
    (compile m d (inner d) start).len ≤ bound m d := by
  induction d with
  | zero =>
    have g := zero_len m (inner 0)
    rw [inner_weight] at g
    obtain ⟨a,b⟩ := compiled start (zero_pure (inner_pure 0) m)
    obtain ⟨c,e⟩ := seal_cost m
    simp only [Select.query,md,len] at a b
    rw [compile,md,md_rename,len,re_len]
    simp only [bound,Nat.one_mul,Nat.mul_zero]
    omega
  | succ d ih =>
    obtain ⟨g,f⟩ := sync_bound m (d+1) (inner (d+1))
    have l := scale m d (inner (d+1))
    have u := check_pure (inner_pure (d+1)) m d
    rw [inner_weight] at l f
    simp only [compile,md,da,len,re_len,md_rename,u] 
    unfold bound at *
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at *
    omega
theorem syntax_bound (m d : Nat) : (Rank.query m d).md = d+1 ∧
    (Rank.query m d).len ≤ bound m d+2 := by
  obtain ⟨a,b⟩ := compiled_rank m d
  simp only [Rank.query,da,md,len,a]; omega
end IK.Rank
