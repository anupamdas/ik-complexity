import IK.BoardCorrect
import IK.RankLen
namespace IK.Rank.Board
open Tile F Select IPC Carry
variable {γ : Type} [DecidableEq γ]
theorem twin_weight (d) : weight (twin d) = 1588 := by
  have a (l r : Jobs) : weight (l++r) = weight l+weight r := by
    induction l <;> simp [weight, *,Nat.add_assoc]
  have b (l : Jobs) : weight (l.map older) = weight l := by
    induction l <;> simp [weight,older,re_len, *]
  rw [twin,a,b,inner_weight]

def budget (m d : Nat) := bound m d + 1200000*m + 1000000+40*d
theorem twin_cost (m d) : (compile m d (twin d) start).md = d+1 ∧
    (compile m d (twin d) start).len ≤ budget m d := by
  cases d with
  | zero =>
    have g := zero_len m (twin 0)
    rw [twin_weight] at g
    obtain ⟨a,b⟩ := compiled start (zero_pure (twin_pure 0) m)
    obtain ⟨c,e⟩ := seal_cost m
    simp only [Select.query,md,len] at a b
    rw [compile,md,md_rename,len,re_len]
    unfold budget
    omega
  | succ d =>
    have ih := compiled_rank m d
    obtain ⟨g,f⟩ := sync_bound m (d+1) (twin (d+1))
    have l := scale m d (twin (d+1))
    have u := check_pure (twin_pure (d+1)) m d
    rw [twin_weight] at l f
    simp only [compile,md,da,len,re_len,md_rename,u,budget]
    unfold bound at *
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at *
    omega

def mass : Tasks → Nat
 | [] => 0
 | j::l => j.2.2.len+1+mass l

theorem issued_bound (m d : Nat) (l : Tasks) : (issued m d l).len ≤ (4*m+80)*mass l+400 := by
  have tr (f b) : (track f b).len ≤ 9 := by
    have e := Cost.anyOf (f:=V) (Double.alphabet4.filter fun p => f p == b) (i:=1)
      (fun _ _ => Cost.lit _)
    apply Nat.le_trans e.2
    have t := List.length_filter_le (fun p => f p == b) Double.alphabet4
    have a : Double.alphabet4.length = 4 := rfl
    omega
  have si (k) (b : Bool) : (short d k b).len ≤ 33 := by
    have := tr (if b then next else Prod.fst) true
    have := tr (if b then next else Prod.fst) false
    simp only [short,Samples.matchBits,Samples.onLive,Samples.allOf,I,Z,P,top,len]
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
  have ab (p : D) : (abbreviated d p).len ≤ 33 := by
    rcases p with _|⟨_|_,b⟩
    · exact Nat.le_of_lt (by decide : 1 < 33)
    · exact si _ _
    · rw [abbreviated,re_len]; exact si _ _
  have aux (l : Tasks) :
      (each l fun a =>
        impl (conj (mark .done) (conj ((mark .done).rename up)
          (conj (qual m d a.1) ((qual m d a.2.1).rename up))))
          (disj ((mark .spent).rename up) (sub (abbreviated d) a.2.2))).len ≤ (4*m+80)*mass l+3 := by
    induction l with
    | nil => simp [each,meet,top,len,mass]
    | cons j l ih =>
      have := sub_bound (abbreviated d) (4*m+80) (by omega) (fun p => Nat.le_trans (ab p) (by omega)) j.2.2
      have := qa j.1; have := qa j.2.1
      simp only [each,List.map_cons,meet,len,mark,mass,re_len,Nat.mul_add,Nat.mul_one] at ih ⊢
      omega
  have := aux l
  simp only [issued,len,re_len] at *
  omega

theorem relay_cost (m d l) :
    (each (book m d l) relay).md ≤ 1 ∧
    (each (book m d l) relay).len ≤ 10*(2*m+2+4*(d+2)+mass l)+3 := by
  have aux (l : List A) : (each l relay).md ≤ 1 ∧ (each l relay).len = 10*l.length+3 := by
    induction l with
    | nil => exact ⟨by decide,rfl⟩
    | cons p l ih =>
      change max 1 (each l relay).md ≤ 1 ∧ 1+9+(each l relay).len = _
      rw [List.length_cons]; omega
  have z : (names m (d+2)).length ≤ 2*m+2+4*(d+2) := by
    simpa [stock,weight] using stock_len m (d+2) []
  have r : (l.flatMap (fun j => (vars j.2.2).map key)).length ≤ mass l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons a t ih =>
      have := var_bound a.2.2
      simp only [List.flatMap_cons,List.length_append,List.length_map,mass]; omega
  obtain ⟨u,v⟩ := aux (book m d l)
  exact ⟨u,by rw [v,book,List.length_append]; omega⟩

def charge (m d t : Nat) := budget m d + 10*(2*m+2+4*(d+2)+t) + (4*m+80)*t+500

theorem measure (B : Square γ) (m d) : (sentence B m d).md = d+2 ∧
    (sentence B m d).len ≤ charge m d (mass (jobs B d)) := by
  obtain ⟨a,b⟩ := relay_cost m d (jobs B d)
  obtain ⟨c,e⟩ := twin_cost m d
  have f := issued_bound m d (jobs B d)
  have g := issued_pure (legal B d) m d
  simp only [sentence,paired,link,mark,da,len,re_len,md,md_rename,g,c,charge]
  omega

def cap (t : Nat) := t*(t*24+4) + 32*(t*10+1) + 120 + 4*((2*t)*(2*t))*24

theorem mass_cost (B : Square γ) (d) : mass (jobs B d) ≤ cap B.tiles.length := by
  let T := B.tiles
  let P := printed B d
  let t := T.length*10+1
  have a (k : Place) (u : Bool) (x : γ) : Cost (P.commit k u x) 9 :=
    ⟨rfl,Nat.le_refl _⟩
  have b (k u) : Cost (P.respond k u) t := Cost.anyOf T fun x _ => a k u x
  have c (k) : Cost (P.filled k) (2*t+1) := ((b k false).either (b k true)).up (by omega)
  have z (l : List Place) : Cost (two P here l) (10*t+24) := by
    have r (u) : Cost (P.goal here u l) (3*t+4) := by
      cases l with
      | nil => exact (((b here u).both (Cost.lit _)).arr (Cost.lit _)).up (by omega)
      | cons j l => exact ((b here u).arr ((Cost.lit _).either (c j))).up (by omega)
    have step (u) : Cost (P.step here u l) (5*t+11) :=
      ((Cost.lit _).arr ((r u).arr ((Cost.lit _).either (c here)))).up (by omega)
    exact ((step false).both (step true)).up (by omega)
  have be : Cost (P.beginAt here) (2*t+7) :=
    (((Cost.lit _).arr ((Cost.lit _).either (c here))).arr (Cost.lit _)).up (by omega)
  have ex : Cost (excl P here) (T.length*(T.length*24+4)+3) := by
    have x (u v) : Cost (P.forbid here false true u v) 23 :=
      (((Cost.lit _).both ((a here false u).both (a here true v))).arr (Cost.lit _))
    exact Cost.allOf T fun u _ => Cost.allOf T fun v _ => x u v
  have f : mass (basics B d) ≤ T.length*(T.length*24+4)+32*t+120 := by
    have := (z [east]).2; have := (z [wrap]).2; have := (z []).2
    have := be.2; have := ex.2
    simp only [basics,mass]; unfold P at *; omega
  have add (l r : Tasks) : mass (l++r) = mass l+mass r := by
    induction l <;> simp [mass, *,Nat.add_assoc]
  have sub (l : List (Letter γ × Letter γ)) (i j k) :
      mass (l.map (forbid B d i j k)) = l.length*24 := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      change 23+1+mass (l.map (forbid B d i j k)) = _
      rw [List.length_cons]; omega
  have sub' (l : List (Letter γ × Letter γ)) (i) :
      mass (l.map (endpoint B d i)) = l.length*24 := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      change 23+1+mass (l.map (endpoint B d i)) = _
      rw [List.length_cons]; omega
  have e (q) [DecidablePred q] : (illegal B q).length ≤ (2*T.length)*(2*T.length) := by
    apply Nat.le_trans (List.length_filter_le _ _)
    simp [Square.pairs,Square.letters,Profiles.cross_length,T]
  have := e (fun p => p ∈ B.horizontal); have := e (fun p => p ∈ B.vertical)
  have := e (fun p => p.1 ∈ B.initial); have := e (fun p => p.1 ∈ B.final)
  simp only [jobs,add,sub,sub',cap]
  unfold t at f
  change _ ≤ T.length*(T.length*24+4)+32*(T.length*10+1)+120+4*((2*T.length)*(2*T.length))*24
  omega
end IK.Rank.Board
