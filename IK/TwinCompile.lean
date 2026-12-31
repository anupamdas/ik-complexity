import IK.TwinJob
namespace IK.Rank
open Tile F Select IPC Carry
variable {M : Model A} {m d i j : Nat} {x y : M.W} {l : Tasks}
def key : D → A
 | .inl a => a
 | .inr _ => .pub (.slot 0)
def book (m d : Nat) (l : Tasks) :=
  names m (d+2) ++ l.flatMap (fun j => (vars j.2.2).map key)
def relay (a : A) :=
  conj (impl (da a) (box (da (up (up a))))) (impl (dia (da (up (up a)))) (da a))
def link := impl (atom (up start)) (mark .spent)
def paired (m d : Nat) (l : Tasks) (s : A) :=
  conj (each (book m d l) relay)
    (conj (impl (box (da start)) (da s))
      (conj (impl (da s) (box (da (up (.mark .spent)))))
        (box (conj (compile m d (twin d) start)
          ((conj link (issued m d l)).rename Var.data)))))

theorem coord_pure (m d k w) : (coord m d k w).md = 0 := by
  apply each_pure
  intro i _; simp [on,Samples.allOf,I,Z,P,md,addr_pure]

theorem act_pure (m d i j) (p) : (actual m d i j p).md = 0 := by
  rcases p with _|⟨_|_,_⟩ <;> first | rfl | exact coord_pure .. 

theorem act_vars {a : Task} (h : a ∈ l) (p) (u : p ∈ vars a.2.2) :
    vars (actual m d i j p) ⊆ book m d l := by
  have cmp (k w) (b : k = d ∨ k = d+1) :
      vars (coord m d k w) ⊆ names m (d+2) := by
    have r (r : List Nat) : vars (each r fun i =>
        on d (addr m d i) (P k (w.testBit i))) ⊆ names m (d+2) := by
      induction r with
      | nil => simp [each,meet,top,vars]
      | cons i t ih =>
        intro p f
        rw [each,List.map_cons,meet,vars] at f
        rcases List.mem_append.mp f with f|f
        · have ⟨s,z⟩ := slot_mem m d
          simp only [on,Samples.allOf,I,Z,P,vars,List.mem_append,List.mem_singleton] at f
          rcases f with (rfl|e)|(rfl|rfl)
          · exact in_names (by omega) s
          · exact in_names (by omega : d ≤ d+2) (addr_vars _ _ _ e)
          · exact in_names (by omega) z
          · rcases b with rfl|rfl <;> cases w.testBit i <;> simp [names]
        · exact ih f
    exact r _
  intro r t
  rcases p with p|⟨_|_,v⟩
  · have e := List.mem_singleton.mp (show r ∈ [p] from t)
    subst r
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨a,h,List.mem_map.mpr ⟨.inl p,u,rfl⟩⟩))
  · exact List.mem_append.mpr (.inl (cmp d _ (.inl rfl) t))
  · exact List.mem_append.mpr (.inl (cmp (d+1) _ (.inr rfl) t))

variable {B : K} {o : B.W} {s : A}
def pairedEdge (B : K) (o : B.W) : Span (base B) (twice (base B)) where
  rel x y := B.le o x ∧ B.R x y
  forth := (edge B o).forth
  back := (edge B o).back
theorem reach (h : 0 < m) (q : Safe l)
    (g : B.sat (paired m d l s) o) (f : ¬B.V (.data s) o) (i j) :
    ∃ x, B.le o x ∧ ¬B.V (.data s) x ∧ fulfills m d i j l (base B) x := by
  obtain ⟨a,y,e,r,n⟩ := fail_box (mt (g.2.1 o (B.refl _)) f)
  obtain ⟨k,z⟩ := g.2.2.2 a e y r
  obtain ⟨v,t,c,u,p⟩ := extraction h d (twin_pure d) start B y k n
  have vf := (base B).persist _ t ((rename_sat B Var.data _ _).mp z)
  obtain ⟨w,jw,dw,ds⟩ := obtain_both h q p u c vf.1 vf.2 i j
  obtain ⟨x,rx,ex⟩ := B.back r (B.trans t jw)
  have lox := B.trans e ex
  have cp : Respects (pairedEdge B o) (book m d l) := by
    intro x y b p a
    have l := each_sat.mp g.1 p a
    exact ⟨fun h => l.1 _ b.1 h x (B.refl _) y b.2,fun h => l.2 _ b.1 ⟨y,b.2,h⟩⟩
  refine ⟨x,lox,fun h => dw (g.2.2.1 _ lox h _ (B.refl _) _ rx),?_⟩
  intro b a i1 j1
  apply ((pairedEdge B o).subst (actual m d i j) (actual m d i j) _ (q _ a) _
    (show (pairedEdge B o).rel x w from ⟨lox,rx⟩)).mpr (ds b a i1 j1)
  exact fun _ _ z p t => (pairedEdge B o).preserve cp z (act_pure ..) (act_vars a p t)

theorem simultaneous (h : 0 < m) (q : Safe l)
    (g : B.sat (paired m d l s) o) (f : ¬B.V (.data s) o) :
    ∃ x, B.le o x ∧ ¬B.V (.data s) x ∧ Both m d l (base B) x := by
  have aux (r : List (Nat × Nat)) :
      ∃ x, B.le o x ∧ ¬B.V (.data s) x ∧
        ∀ p ∈ r, fulfills m d p.1 p.2 l (base B) x := by
    induction r with
    | nil => exact ⟨o,B.refl _,f,by simp⟩
    | cons a r ih =>
      obtain ⟨y,e,b,k⟩ := ih
      obtain ⟨x,t,n,u⟩ := reach h q (B.persist _ e g) b a.1 a.2
      refine ⟨x,B.trans e t,n,?_⟩
      intro p i
      rcases List.mem_cons.mp i with rfl|i
      · exact u
      · exact fun _ b v w => (base B).persist _ t (k _ i _ b v w)
  let r := List.range (count m (d+1))
  obtain ⟨x,t,n,u⟩ := aux (Profiles.cross Prod.mk r r)
  exact ⟨x,t,n,fun i a j b => u (i,j) (Profiles.cross_mem _ (List.mem_range.mpr a)
    (List.mem_range.mpr b))⟩
end IK.Rank
