import IK.ExactValue
namespace IK.Exact.Witness
open F Select Round World
variable {n i j k : Nat} {h v : Bool} {p q : Place} {a b : C n i} {x y : World n}

def free (i : Nat) (h : Bool) (w : Nat) (t : j < n) : C n i :=
  ⟨h,j,w,n,n,false,t,by omega,.inl rfl,by simp⟩
theorem startFree (e : wild i p h) (w : Nat) (t : j < n) :
    Entry n i p (free i h w t) := .inl ⟨e,rfl,rfl,rfl⟩

theorem initial (e : 0 < credit n i) (t : j < n) (w : Nat) (p : Place) :
    ∃ c : C n i, Entry n i p c ∧ c.h = phase i ∧ c.j = j ∧ c.w = w := by
  by_cases z : n ≤ credit n i
  · have l : i < last n := by unfold credit rounds at *; omega
    let c : C n i := ⟨phase i,j,w,n,n,true,t,by omega,.inl rfl,fun _ => ⟨rfl,rfl,l⟩⟩
    exact ⟨c,.inr ⟨rfl,e,.inl ⟨z,rfl⟩⟩,rfl,rfl,rfl⟩
  have l : credit n i < n := by omega
  by_cases b : j = 0
  · let c : C n i := ⟨phase i,j,w,credit n i,n,false,by omega,by omega,.inl rfl,by simp⟩
    exact ⟨c,.inr ⟨rfl,e,.inr ⟨l,rfl,.inl ⟨b,rfl,rfl⟩⟩⟩,rfl,rfl,rfl⟩
  · have u : 0 < j := by omega
    let c : C n i := ⟨phase i,j,w,n,0,false,t,by omega,.inr ⟨u,rfl⟩,by simp⟩
    exact ⟨c,.inr ⟨rfl,e,.inr ⟨l,rfl,.inr ⟨u,rfl,rfl⟩⟩⟩,rfl,rfl,rfl⟩

theorem advance (e : a.j+1 < a.cap) (t : k < n) (g : a.j < k) (v : Bool) :
    ∃ c : C n i, Step a c ∧ c.j = k ∧ c.w.testBit k = v := by
  obtain ⟨w,z,eq⟩ := addBit a.w k v
  have u : ∀ l, l ≤ a.j → a.w.testBit l = w.testBit l :=
    fun l h => z.2 l (by omega)
  by_cases f : a.cap = n ∨ k = a.j+1
  · have l := a.skipOK
    let c : C n i := ⟨a.h,k,w,a.cap,a.hole,a.real,by omega,a.bound,by omega,a.sound⟩
    exact ⟨c,⟨e,g,rfl,u,.inl ⟨⟨rfl,rfl,rfl⟩,f⟩⟩,rfl,eq⟩
  have l := a.bound
  have j : a.j+1 < k := by omega
  let c : C n i := ⟨a.h,k,w,n,a.j+1,false,t,by omega,.inr ⟨j,rfl⟩,by simp⟩
  exact ⟨c,⟨e,g,rfl,u,.inr ⟨by omega,j,rfl,rfl,rfl⟩⟩,rfl,eq⟩

theorem obtain_choice (x : World n) (_t : k < n) (e : ∃ c : C n i, Edge x (chk c p) ∧
    c.h = h ∧ c.j = k ∧ c.w.testBit k = v) :
    listed x (arg n (.choose h k v)) := by
  obtain ⟨c,f,g,r,a⟩ := e
  exact .inl ⟨chk c p,f,⟨g.symm,r.symm⟩,Nat.le_of_eq r.symm,
    by rw [←r]; exact c.kept,a⟩

theorem mac_choice (p : Place) (v : Bool) (t : k < n) (e : h = phase i ∨ wild i p h) :
    listed (mac (n:=n) i p) (arg n (.choose h k v)) := by
  obtain ⟨w,_,z⟩ := addBit 0 k v
  rcases e with rfl|e
  · by_cases u : 0 < credit n i
    · obtain ⟨c,a,b,d,r⟩ := initial u t w p
      exact obtain_choice (p:=p) _ t ⟨c,.start a,b,d,r ▸ z⟩
    · exact .inr (.inr ⟨_,_,_,rfl,by omega,rfl,t⟩)
  · exact obtain_choice (p:=p) _ t ⟨free i h w t,.start (startFree e w t),rfl,rfl,z⟩

theorem chk_choice (p : Place) (v : Bool) (t : k < n) (e : a.j < k) :
    listed (chk a p) (arg n (.choose a.h k v)) := by
  by_cases u : a.j+1 < a.cap
  · obtain ⟨c,w,d,b⟩ := advance u t e v
    exact obtain_choice (p:=p) _ t ⟨c,.step w,w.2.2.1.symm,d,b⟩
  · have j := a.below
    exact .inr (.inr ⟨_,_,_,rfl,by omega,by omega,rfl,e,t⟩)

theorem info_pass (e : To p q) {f} (d : info n p f) : info n q f := by
  cases f <;> simp only [info,e.1,e.2.1] at * <;> exact d

theorem flag_pass {f} (e : Edge x y) (d : label x (.bit f)) : label y (.bit f) := by
  cases e with
  | loop => exact d
  | next e u => exact info_pass u d
  | start e =>
    cases f with
    | g => exact False.elim d
    | _ => exact d
  | @step i p a b s =>
    cases f with
    | g j v =>
      obtain ⟨l,h,u⟩ := d
      have := s.2.1
      refine ⟨by omega,?_,(s.2.2.2.1 j l).symm.trans u⟩
      rcases s.2.2.2.2 with ⟨⟨_,w,_⟩,_⟩|⟨_,_,_,w,_⟩ <;> omega
    | _ => exact d

theorem no_end (e : Edge x y) (h : endCheck x) : False := by
  cases e with
  | step s => have := s.1; simp only [endCheck] at h; omega
  | _ => exact h

def contrary (f : Flag) : Bool := match f with
 | .g _ b => !b
 | _ => false

theorem absent (hn : 0 < n) (r : paid x 1) {f} (h : ¬label x (.bit f))
    (z : ¬endCheck x) : ∃ y, Edge x y ∧ ¬label y (.bit f) := by
  cases x with
  | mac i p =>
    obtain ⟨w,_,u⟩ := addBit 0 0 (contrary f)
    obtain ⟨c,e,_,j,b⟩ := initial (i:=i) r hn w p
    refine ⟨_,.start e,?_⟩
    cases f with
    | g k v =>
      intro d
      have : k = 0 := by have l : k ≤ c.j := d.1; omega
      subst k
      have a := d.2.2
      rw [b,u] at a
      simp [contrary] at a
    | _ => exact h
  | chk c p =>
    have u := c.below; have v := c.bound; simp only [endCheck] at z
    obtain ⟨b,e,j,a⟩ := advance (a:=c) (k:=c.j+1) (by omega) (by omega)
      (by omega) (contrary f)
    refine ⟨_,.step e,?_⟩
    cases f with
    | g k v =>
      rintro ⟨t,s,d⟩
      by_cases q : k = c.j+1
      · subst k; rw [a] at d; simp [contrary] at d
      · have tk : k ≤ c.j := by omega
        apply h
        refine ⟨tk,?_,(e.2.2.2.1 k tk).trans d⟩
        rcases e.2.2.2.2 with ⟨⟨_,w,_⟩,_⟩|⟨_,w,_⟩ <;> omega
    | _ => exact h
end IK.Exact.Witness
