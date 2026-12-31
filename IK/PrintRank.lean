import IK.PrintRules
/-! Instrumentation of the recursive rank compiler. The recursive
output is attached by a pointer. Its strict subterms are never
expanded a second time at the next rank. -/
namespace IK.Print
open F Rank Select Resource
variable {n m d : Nat}

def starter (m : Nat) (l : Jobs) : Run (F (Var A)) :=
  let z := batch (basicClause m) l
  let s := selector start z.out
  let r := tree (sealZero m)
  ⟨conj (r.out.rename Var.data) s.out,
    r.steps+16*r.out.len+z.steps+s.steps+16⟩

def seeds (n) := (61*n+36)*1588+3
def baseCost (n) :=
  16*(4*n+11) + 16*(4*n+11) + (16*1588+64*seeds n) +
  (200*seeds n+450*(n+n)+550) + 16

theorem starter_spec (l : Jobs) (a : m ≤ n) (w : weight l ≤ 1588) :
    (starter m l).out = compile m 0 l start ∧ (starter m l).steps ≤ baseCost n := by
  obtain ⟨u,b⟩ := basic_spec m l
  obtain ⟨q,v⟩ := selector_ok start (zero m l)
  have f : (zero m l).len ≤ seeds n := Nat.le_trans (zero_len ..)
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega) w) _)
  have c := tree_cost (sealZero m)
  have s := (seal_cost m).2
  simp only [starter,tree_ok,u,q,compile,baseCost]; exact ⟨trivial,by omega⟩

/-- The nonrecursive templates use two Boolean tiles and two tables
of sixteen candidate pairs. This also pays for duplicating and
lifting the template in the twin case. -/
def fixed (l : Jobs) : Run Jobs := ⟨l,256*(1+weight l)⟩

def copyLayer (m d : Nat) (l : Jobs) := copies Prod.snd letter copyRule m d l
def stockCost (n w) := copyCost n n w (10*(2*n+2+4*n+w)+3)
theorem copyLayer_spec (l : Jobs) (a : m ≤ n) (b : d ≤ n) (w : weight l ≤ 1588) :
    (copyLayer m d l).out = syn m d l ∧
    (copyLayer m d l).steps ≤ stockCost n 1588 := by
  have t := copies_spec Prod.snd letter copyRule m d l
  rw [volume_weight] at t
  refine ⟨t.1,Nat.le_trans t.2 ?_⟩
  have s : (syn m d l).len ≤ 10*(2*n+2+4*n+1588)+3 :=
    Nat.le_trans (sync_bound ..).2 (by omega)
  change copyCost m d (weight l) (syn m d l).len ≤ _
  unfold stockCost copyCost; omega

def grow (m d : Nat) (l : Jobs) (subtree : Run (F (Var A))) : Run (F (Var A)) :=
  let c := copyLayer m (d+1) l
  let p := testRank m d l
  ⟨conj c.out (conj (impl (box (da start)) (da start))
    (conj (impl (da start) (box (da (.mark .spent))))
      (box (conj subtree.out (p.out.rename Var.data))))),
   subtree.steps+(c.steps+p.steps+16*p.out.len+320)⟩

def packet (n) := (2*n+60)*1588+200
def stepCost (n) := stockCost n 1588+(16*1588+64*packet n)+16*packet n+320
def layer (n) := baseCost n + stepCost n + 256*(1+794)

theorem grow_spec (l : Jobs) (s : Run (F (Var A)))
    (e : s.out = compile m d (inner d) start)
    (a : m ≤ n) (b : d+1 ≤ n) (w : weight l ≤ 1588) :
    (grow m d l s).out = compile m (d+1) l start ∧
    (grow m d l s).steps ≤ s.steps+stepCost n := by
  obtain ⟨u,c⟩ := copyLayer_spec l a b w
  obtain ⟨z,t⟩ := testRank_ok m d l
  have h : (check m d l).len ≤ packet n := Nat.le_trans (scale ..)
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega) w) _)
  simp only [grow,u,z,e,compile,stepCost]
  exact ⟨trivial,by omega⟩

def rank (m : Nat) : Nat → Jobs → Run (F (Var A))
 | 0,l => starter m l
 | d+1,l =>
    let j := fixed (inner d)
    let r := rank m d j.out
    let s := grow m d l r
    ⟨s.out,s.steps+j.steps⟩

theorem rank_spec (l : Jobs) (a : m ≤ n) (b : d ≤ n) (w : weight l ≤ 1588) :
    (rank m d l).out = compile m d l start ∧ (rank m d l).steps ≤ (d+1)*layer n := by
  induction d generalizing l with
  | zero =>
    rw [rank,Nat.one_mul]
    exact ⟨(starter_spec l a w).1,Nat.le_trans (starter_spec l a w).2
      (by unfold layer; omega)⟩
  | succ d ih =>
    obtain ⟨r,t⟩ := ih (inner d) (by omega) (by rw [inner_weight]; decide)
    obtain ⟨g,u⟩ := grow_spec l (rank m d (inner d)) r a b w
    refine ⟨g,?_⟩
    rw [rank,Nat.succ_mul]
    dsimp only [fixed]
    rw [inner_weight]
    have z : stepCost n + 256*(1+794) ≤ layer n := by unfold layer; omega
    omega

def relayLayer (m d : Nat) (l : Tasks) := copies (fun j : Task => j.2.2) key relay m (d+2) l
theorem relayLayer_spec (l : Tasks) (a : m ≤ n) (b : d ≤ n) (w : Board.mass l ≤ Board.cap n) :
    (relayLayer m d l).out = each (book m d l) relay ∧
    (relayLayer m d l).steps ≤ stockCost (n+2) (Board.cap n) := by
  have t := copies_spec (fun j : Task => j.2.2) key relay m (d+2) l
  rw [volume_mass] at t
  refine ⟨t.1,Nat.le_trans t.2 ?_⟩
  have s := (Board.relay_cost m d l).2
  change copyCost m (d+2) (Board.mass l) (each (book m d l) relay).len ≤ _
  unfold stockCost copyCost; omega

def finish (m d : Nat) (l : Tasks) : Run (F (Var A)) :=
  let j := fixed (twin d)
  let r := rank m d j.out
  let c := relayLayer m d l
  let p := issue m d l
  let f := conj c.out (conj (impl (box (da start)) (da start))
    (conj (impl (da start) (box (da (up (.mark .spent)))))
      (box (conj r.out ((conj link p.out).rename Var.data)))))
  ⟨impl f (da start),j.steps+r.steps+c.steps+p.steps+16*p.out.len+512⟩

def issueCost (n) := (4*n+80)*Board.cap n+400
def finishCost (n) := 256*(1+1588)+(n+1)*layer n+stockCost (n+2) (Board.cap n)+
  (16*Board.cap n+64*issueCost n)+16*issueCost n+512

theorem finish_spec (l : Tasks) (a : m ≤ n) (b : d ≤ n) (w : Board.mass l ≤ Board.cap n) :
    (finish m d l).out = impl (paired m d l start) (da start) ∧
    (finish m d l).steps ≤ finishCost n := by
  obtain ⟨r,t⟩ := rank_spec (twin d) a b (by rw [Board.twin_weight]; decide)
  obtain ⟨g,u⟩ := relayLayer_spec l a b w
  obtain ⟨p,h⟩ := issue_ok m d l
  have s : (issued m d l).len ≤ issueCost n := Nat.le_trans (Board.issued_bound ..)
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega) w) _)
  have z : (rank m d (twin d)).steps ≤ (n+1)*layer n := Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.succ_le_succ b))
  simp only [finish,fixed,Board.twin_weight,r,g,p,paired,finishCost]
  exact ⟨trivial,by omega⟩

theorem cap_poly : Polynomial Board.cap := by
  unfold Board.cap
  repeat' first | apply Polynomial.add | apply Polynomial.mul | exact Polynomial.base | exact Polynomial.const _

theorem stock_poly {x y : Nat → Nat} (a : Polynomial x) (b : Polynomial y) :
    Polynomial (fun n => stockCost (x n) (y n)) := by
  unfold stockCost copyCost
  repeat' first | apply Polynomial.add | apply Polynomial.mul | exact a | exact b | exact Polynomial.const _

theorem layer_poly : Polynomial layer := by
  have f := Polynomial.base
  have c := Polynomial.const
  have s : Polynomial seeds := ((c 61 |>.mul f |>.add (c 36)).mul (c 1588)).add (c 3)
  have p : Polynomial packet := ((c 2 |>.mul f |>.add (c 60)).mul (c 1588)).add (c 200)
  have z := f.add f
  have b := ((c 4).mul f).add (c 11)
  have u := (c 16).mul b
  have a : Polynomial baseCost :=
    ((((u.add u).add ((c (16*1588)).add ((c 64).mul s))).add
      ((((c 200).mul s).add ((c 450).mul z)).add (c 550))).add (c 16))
  have g : Polynomial stepCost :=
    ((((stock_poly f (c 1588)).add ((c (16*1588)).add ((c 64).mul p))).add
      ((c 16).mul p)).add (c 320))
  exact (a.add g).add (c (256*(1+794)))

theorem finish_poly : Polynomial finishCost := by
  have f := Polynomial.base
  have c := Polynomial.const
  have h : Polynomial issueCost := ((((c 4).mul f).add (c 80)).mul cap_poly).add (c 400)
  have u := (c (256*(1+1588))).add ((f.add (c 1)).mul layer_poly)
  have p := u.add (stock_poly (f.add (c 2)) cap_poly)
  exact ((p.add (((c 16).mul cap_poly).add ((c 64).mul h))).add ((c 16).mul h)).add (c 512)
end IK.Print
