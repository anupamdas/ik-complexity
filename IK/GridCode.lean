import IK.GridCodeLower
import IK.GridCodeUpper
/-!
Lemma 4.2 on ordinary binary languages. The fixed-rank version has
two equivalent conventions. In fixed the rank field is required to
equal d, whereas in constant the rank is omitted altogether.
-/
namespace IK.GridCode
open Resource Resource.Stack.Code Dict Emit Machine Profiles
open Resource.Stack (Word)

theorem fixed_complete {d} (t : 1 ≤ d) : SpaceComplete d (fixed d) := by
  cases d
  · omega
  · exact ⟨fixed_upper _,fixed_hard _⟩

theorem uniform_complete : TowerComplete uniform := ⟨uniform_upper,uniform_hard⟩

def insert (d : Nat) (s : Word) := frame (base s) (frame d (rest s))
def remove (s : Word) := frame (base s) (rest (rest s))
def constant (d : Nat) (s : Word) := remove (insert d s) = s ∧ fixed d (insert d s)

theorem insert_poly (d) : Poly (insert d) :=
  (frame_cost base_cost (frame_cost (N.const d)
    ((W.input id).map rest_poly))).run Realizes.identity
theorem remove_poly : Poly remove :=
  (frame_cost base_cost ((W.input id).map (rest_poly.compose rest_poly))).run Realizes.identity

theorem plain_encoded {m d S} (p : 2 ≤ m) (q : 1 ≤ d) (h : Admissible S) :
    constant d (frame m (board S)) ↔ S.wins (tower m (d-1)) := by
  have a : insert d (frame m (board S)) = encode m d S := by simp [insert,base,encode]
  have b : remove (encode m d S) = frame m (board S) := by simp [remove,encode,base]
  rw [constant,a,b,fixed_encoded p q h]; simp

theorem plain_spec (d s) :
    constant d s ↔ ∃ m S, frame m (board S) = s ∧ 2 ≤ m ∧ 1 ≤ d ∧
      Admissible S ∧ S.wins (tower m (d-1)) := by
  constructor
  · rintro ⟨u,t,v,g⟩
    obtain ⟨w,p,q,h⟩ := v
    rw [t] at q g w
    refine ⟨_,_,?_,p,q,h,g⟩
    apply Eq.trans _ u
    have t := congrArg remove w
    rw [remove,base_read,encode,rest_frame,rest_frame] at t
    exact t
  · rintro ⟨m,S,rfl,p,q,h,g⟩
    exact (plain_encoded p q h).mpr g

theorem constant_upper (d) : ExponentialSpace d (constant d) := by
  have v := PD.eq ((insert_poly d).compose remove_poly) Realizes.identity
  apply Transduce.pre_space false
    (v.branch ((insert_poly d).compose (translateAt_cost d)) (Realizes.const []))
  intro s
  rw [constant]
  by_cases e : remove (insert d s) = s
  · simpa [e] using translateAt_ok d (insert d s)
  · simpa [e] using (Classification.missing_target .k false d)

theorem constant_fast {d} {L : Resource.Binary} (h : ExponentialSpace (d+1) L) :
    Fast L (constant (d+1)) := by
  obtain ⟨_,t,Q,σ,q,z,D,g⟩ := h
  letI : DecidableEq Q := q
  letI : DecidableEq σ := z
  obtain ⟨k,w⟩ := D.fixed false g t
  refine ⟨_,(produce_cost D (fixed_prepare D false k d)).compose remove_poly,?_⟩
  intro s
  have e : insert (d+1) (remove (produce D k (fun _ => d) s)) = produce D k (fun _ => d) s := by
    simp [insert,remove,produce,base,encode]
  simp only [constant,e,fixed,produce_ok D w]
  rw [produce,rank_read]; simp

theorem constant_complete {d} (t : 1 ≤ d) : SpaceComplete d (constant d) := by
  cases d
  · omega
  · exact ⟨constant_upper _,fun _ h => (constant_fast h).cost⟩
theorem uniform_spec (s) :
    uniform s ↔ ∃ m d S, encode m d S = s ∧ 2 ≤ m ∧ 1 ≤ d ∧
      Admissible S ∧ S.wins (tower m (d-1)) := by
  constructor
  · rintro ⟨⟨u,p,q,h⟩,g⟩
    exact ⟨_,_,_,u,p,q,h,g⟩
  · rintro ⟨m,d,S,rfl,p,q,h,g⟩
    exact (encoded p q h).mpr g

/-- Natural-number tile labels use little-endian binary, with the
empty word representing zero. The surrounding length fields distinguish
this name from the end of a table. -/
theorem numeral_unique (i j) : Index.word i = Index.word j → i = j := by
  intro h
  have t : Input.bits (.atom i) = Input.bits (.atom j) := by
    rw [Input.bits,Input.bits,← Index.encoded,← Index.encoded,h]
  exact F.atom.inj (Input.unique.mp t)

theorem numbered {m d} (S : Tile.Square Nat) (p : 2 ≤ m) (q : 1 ≤ d) (h : Admissible S) :
    uniform (encode m d (rename Index.word S)) ↔ S.wins (tower m (d-1)) :=
  (encoded p q (admissible _ h)).trans (wins numeral_unique S _)

theorem numbered_fixed {m d} (S : Tile.Square Nat) (p : 2 ≤ m) (q : 1 ≤ d) (h : Admissible S) :
    constant d (frame m (board (rename Index.word S))) ↔ S.wins (tower m (d-1)) :=
  (plain_encoded p q (admissible _ h)).trans (wins numeral_unique S _)
end IK.GridCode
