import IK.ReaderMarkers
import IK.Binary
/-! An actual offending successor pair and all explicit marker tests.
At a higher rank, `Bridge.incorrect` permits replacing the explicit
list of pair checks by an already realized lower-rank call. -/
namespace IK.Reader
open F Select Samples
def alphabet : List Pair := [(false,false),(false,true),(true,false),(true,true)]
theorem contains (p : Pair) : p ∈ alphabet := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> simp [alphabet]

def allowed : List (Pair × Pair) :=
  (alphabet.flatMap (fun p => alphabet.map (Prod.mk p))).filter
    (fun z => if z.1 = (true,false) then decide (z.2 = (true,false) ∨ z.2 = (false,true))
      else decide (z.2.1 = z.2.2))

theorem allowed_ok (p q : Pair) : (p,q) ∈ allowed ↔ Binary.ok p q := by
  rw [allowed,List.mem_filter]
  have h : (p,q) ∈ alphabet.flatMap (fun p => alphabet.map (Prod.mk p)) :=
    List.mem_flatMap.mpr ⟨_,contains p,List.mem_map_of_mem (contains q)⟩
  simp only [h,true_and,Binary.ok,Binary.lead]
  split <;> simp

variable {α γ : Type} {M : Model α} {w : M.W}
namespace Addresses
variable (a : Addresses M w Nat)

def uniqueRule : F (Name α Pair) :=
  conj (onLive (data a.I) (data a.Z) (someF alphabet marker))
    (each alphabet fun p => each alphabet fun q =>
      if p = q then top else impl (conj (data a.I) (conj (marker p) (marker q))) (data a.Z))

def checks (n : Nat) :=
  conj a.uniqueRule
    (conj (allOf (data a.I) (data a.Z) (data (a.code 0))
      (someF [(true,false),(false,true)] marker))
    (conj (allOf (data a.I) (data a.Z) (data (a.code (n-1)))
      (someF [(false,false),(false,true),(true,true)] marker))
    (each (List.range (n-1)) fun i => pass allowed (data a.I) (data a.Z) marker
      (data (a.code i)) (data (a.code (i+1))))))

theorem exclusive (u v) :
    (a.reader u v).sat a.uniqueRule (a.edge u v).root := by
  refine ⟨Samples.test.mpr ?_,each_sat.mpr ?_⟩
  · intro y _ l _
    obtain ⟨p,h⟩ := a.unique u v y l
    exact some_sat.mpr ⟨p,contains p,(h p).mpr rfl⟩
  · intro p _
    apply each_sat.mpr
    intro q _
    split
    · exact Model.always _
    · rename_i h
      intro y _ g
      apply Classical.byContradiction
      intro z
      obtain ⟨k,s⟩ := a.unique u v y ⟨g.1,z⟩
      exact h (((s p).mp g.2.1).trans ((s q).mp g.2.2).symm)

theorem endpoint (u v) (i : Nat) {L : List Pair} (h : label u v i ∈ L) :
    (a.reader u v).sat (allOf (data a.I) (data a.Z) (data (a.code i))
      (someF L marker)) (a.edge u v).root :=
  Samples.test.mpr (fun x e s c =>
    some_sat.mpr ⟨_,h,Samples.test.mp (a.lower u v i) x e s c⟩)

theorem genuine {u v n : Nat} (p : 0 < n) (h : u < 2^n) (g : v < 2^n) (s : v = u+1) :
    (a.reader u.testBit v.testBit).sat (a.checks n) (a.edge u.testBit v.testBit).root := by
  obtain ⟨l,c,r⟩ := (Binary.increment p h g).mpr s
  refine ⟨a.exclusive ..,a.endpoint _ _ _ ?_,a.endpoint _ _ _ ?_,each_sat.mpr ?_⟩
  · simpa [Binary.lead,Binary.pairAt,label] using l
  · change Binary.pairAt u v (n-1) ∈ _
    unfold Binary.ends at r
    generalize Binary.pairAt u v (n-1) = t at *
    rcases t with ⟨b,d⟩; cases b <;> cases d <;> simp_all
  · intro i e
    have := List.mem_range.mp e
    exact a.adjacent _ _ ((allowed_ok ..).mpr (c i (by omega)))

theorem bad_pair {u v n : Nat} (p : 0 < n) (h : u < 2^n) (g : v < 2^n) (s : v = u+1)
    {x y : M.W} (l : M.le w x) (r : M.le w y)
    {I Z : F α} (e : live M I Z x) (d : live M I Z y)
    (pi : I.md = 0) (pz : Z.md = 0)
    {B : Bool → F α} (pb : ∀ k, (B k).md = 0)
    (first : Represents M x a.I a.Z a.code B u.testBit)
    (second : Represents M y a.I a.Z a.code B v.testBit)
    {V : γ → F α} (pv : ∀ k, (V k).md = 0) {i j : γ}
    (f : ∀ k, M.sat (V k) x → k = i) (t : ∀ k, M.sat (V k) y → k = j)
    {J : List (γ × γ)} (off : (i,j) ∉ J) :
    let N := (a.edge u.testBit v.testBit).attach
    let m := matchBits (data a.I) (data a.Z) (fun b => data (B b))
    (∀ q : F α, Guarded q → ∀ z, N.sat (q.rename Name.old) (.inl z) ↔ M.sat q z) ∧
    N.sat (box (impl K (a.checks n))) (.inl w) ∧
    ¬N.sat (Reader.test K T (pass J (data I) (data Z) (fun k => data (V k))
      (m left) (m right))) (.inl w) := by
  let b := a.edge u.testBit v.testBit
  exact ⟨fun _ z => b.preserve z,b.incorrect l r e d pi pz pv f t off
    (a.matches_left _ _ l pb first) (a.matches_right _ _ r pb second)
    (fun _ _ => Iff.rfl) (a.genuine p h g s)⟩
end Addresses
end IK.Reader
