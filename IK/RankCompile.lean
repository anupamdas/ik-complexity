import IK.RankMatch
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d i w : Nat} {x y : M.W} {l : Jobs}

def gated (a b : F A) := impl (conj (mark .done) a) (disj (mark .spent) b)
def check (m d : Nat) (l : Jobs) :=
  conj (gated top (uniqueV d)) (each l fun j => gated (qual m d j.1) (inside d j))

def End (M : Model A) (y : M.W) := M.V (.mark .done) y ∧ ¬M.V (.mark .spent) y

theorem check_iff : M.sat (check m d l) x ↔ ∀ y, M.le x y → End M y →
    M.sat (uniqueV d) y ∧ ∀ j ∈ l, M.sat (qual m d j.1) y → M.sat (inside d j) y := by
  constructor
  · intro t y e u
    exact ⟨(t.1 y e ⟨u.1,M.always⟩).resolve_left u.2,
      fun j b z => (each_sat.mp t.2 j b y e ⟨u.1,z⟩).resolve_left u.2⟩
  · intro t
    refine ⟨?_,each_sat.mpr fun j b => ?_⟩
    · intro y e r
      by_cases g : M.V (.mark .spent) y
      · exact .inl g
      · exact .inr (t y e ⟨r.1,g⟩).1
    · intro y e r
      by_cases g : M.V (.mark .spent) y
      · exact .inl g
      · exact .inr ((t y e ⟨r.1,g⟩).2 j b r.2)

abbrev K := Model (Var A)
def da (p : A) : F (Var A) := atom (.data p)
def copyRule (p : A) :=
  conj (impl (da p) (box (da (up p)))) (impl (dia (da (up p))) (da p))
def syn (m d) (l : Jobs) := each (stock m d l) copyRule

def start := A.mark .start
def compile (m : Nat) : Nat → Jobs → A → F (Var A)
 | 0,l,s => conj ((sealZero m).rename Var.data) (body s (zero m l))
 | d+1,l,s =>
   conj (syn m (d+1) l) (conj (impl (box (da start)) (da s))
     (conj (impl (da s) (box (da (.mark .spent))))
       (box (conj (compile m d (inner d) start) ((check m d l).rename Var.data)))))
def Ready (m d : Nat) (l : Jobs) (s : A) (M : Model A) (x : M.W) :=
  ¬ M.V s x ∧ Total m d M x ∧ All m d l M x

variable {B : K} {u v : B.W} {s : A}
theorem syn_iff : B.sat (syn m d l) u ↔ ∀ x, B.le u x → ∀ y, B.R x y →
    ∀ p ∈ stock m d l, B.V (.data p) x ↔ B.V (.data (up p)) y := by
  constructor
  · intro h x e y r p a
    have q := each_sat.mp h p a
    exact ⟨fun g => q.1 _ e g _ (B.refl _) y r,fun g => q.2 _ e ⟨y,r,g⟩⟩
  · intro h
    apply each_sat.mpr
    intro p a
    refine ⟨fun x e g z t y r => (h _ (B.trans e t) _ r p a).mp (B.mono t g),?_⟩
    rintro x e ⟨y,r,g⟩
    exact (h x e y r p a).mpr g

def edge (B : K) (u : B.W) : Span (base B) (view (base B) up) where
  rel x y := B.le u x ∧ B.R x y
  forth := by
    rintro x y z ⟨e,r⟩ l
    obtain ⟨v,j,k⟩ := B.forth r l
    exact ⟨v,⟨B.trans e l,j⟩,k⟩
  back := by
    rintro x y z ⟨e,r⟩ l
    obtain ⟨v,j,k⟩ := B.back r l
    exact ⟨v,⟨B.trans e k,j⟩,k⟩

def works (m d : Nat) (l : Jobs) (s : A) :=
  ∀ (B : K) (u : B.W), B.sat (compile m d l s) u → ¬ B.V (.data s) u →
    ∃ v, B.le u v ∧ Ready m d l s (base B) v

theorem one (h : 0 < m) (q : Pure l) (ih : works m d (inner d) start)
    (b : B.sat (compile m (d+1) l s) u) (f : ¬B.V (.data s) u) (w : Nat) :
    ∃ x, B.le u x ∧ ¬B.V (.data s) x ∧ Total m (d+1) (base B) x ∧
       ∀ j ∈ l, need (count m (d+1)) w j.1 → (base B).sat (ext m (d+1) w j) x := by
  obtain ⟨a,y,e,r,n⟩ := fail_box (mt (b.2.1 u (B.refl _)) f)
  obtain ⟨g,t⟩ := b.2.2.2 a e y r
  obtain ⟨v,k,z,total,req⟩ := ih B y g n
  obtain ⟨o,j,c,p⟩ := complete (width_pos h d) (duties h req) z w
  have yo := B.trans k j
  have dty := check_iff.mp ((rename_sat B Var.data _ _).mp t) o yo ⟨c.2.2,c.2.1⟩
  have wd : Rep (base B) o m d w := ⟨total.more j,p,dty.1⟩
  obtain ⟨x,rx,ax⟩ := B.back r yo
  have ux := B.trans e ax
  have cp : Respects (edge B u) (stock m (d+1) l) :=
    fun a y r => syn_iff.mp b.1 a r.1 y r.2
  have re : (edge B u).rel x o := ⟨ux,rx⟩
  have big := (gets_total req total).more j
  refine ⟨x,ux,fun k => c.2.1 (b.2.2.1 _ ux k x (B.refl _) _ rx),
    (edge B u).totals (fun a y r _ i => cp a y r _ (List.mem_append.mpr (.inl i))) re
      (total_view big),?_⟩
  intro a t l
  exact ((edge B u).preserve cp re (ext_pure _ _ _ (q a t)) (ext_vars t)).mpr
    ((wd.resolve _ (q a t)).mp (dty.2 a t (wd.eligible _ l)))

theorem gatherAll (h : 0 < m) (q : Pure l) (ih : works m d (inner d) start)
    (b : B.sat (compile m (d+1) l s) u) (f : ¬B.V (.data s) u) (ws : List Nat) :
    ∃ x, B.le u x ∧ ¬B.V (.data s) x ∧ Total m (d+1) (base B) x ∧
       ∀ w ∈ ws, ∀ j ∈ l, need (count m (d+1)) w j.1 → (base B).sat (ext m (d+1) w j) x := by
  induction ws with
  | nil =>
    obtain ⟨x,e,k,t,_⟩ := one h q ih b f 0
    exact ⟨x,e,k,t,by simp⟩
  | cons w ws g =>
    obtain ⟨v,j,k,_,p⟩ := g
    obtain ⟨x,e,n,t,r⟩ := one h q ih (B.persist _ j b) k w
    refine ⟨x,B.trans j e,n,t,?_⟩
    intro i a
    rcases List.mem_cons.mp a with rfl|a
    · exact r
    · exact fun _ u z => (base B).persist _ e (p i a _ u z)

theorem extraction (h : 0 < m) (d) (q : Pure l) (s) : works m d l s := by
  induction d generalizing l s with
  | zero =>
    intro B u b f
    obtain ⟨v,t,k,p⟩ := gather (zero_pure q m) b.2 f (List.range (2^(m+m)))
    have g := (rename_sat B Var.data _ _).mp b.1
    exact ⟨v,t,k,(sealed_iff.mp g).more t,(zero_iff h q).mp
      (fun _ a => p _ (List.mem_range.mpr a))⟩
  | succ d ih =>
    intro B u b f
    obtain ⟨v,t,k,p,w⟩ := gatherAll h q (ih (inner_pure d) start) b f (List.range (count m (d+1)))
    exact ⟨v,t,k,p,fun _ a => w _ (List.mem_range.mpr a)⟩

def query (m d : Nat) := impl (compile m d (inner d) start) (da start)
theorem law_pure (d) : Pure (law d) :=
  fun _ h => inner_pure d _ (List.mem_cons_of_mem _ h)

theorem harvest (h : 0 < m) (d : Nat) (f : ¬B.sat (query m d) u) :
    ∃ ys : List B.W, ys.length = Profiles.tower m (d+2) ∧ ys.Pairwise (Play.Inc B) ∧
       ∀ y ∈ ys, B.le u y := by
  obtain ⟨v,e,t,z⟩ := fail_imp f
  obtain ⟨x,g,k,_,p⟩ := extraction h d (inner_pure d) start B v t z
  obtain ⟨_,ys,l,a,b⟩ := winning (duties h p) k
  exact ⟨ys,l,a,fun y j => B.trans e (B.trans g (b y j))⟩
end IK.Rank
