import IK.BoardTask
namespace IK.Rank.Board
open Tile F Select IPC Carry
variable {γ : Type} [DecidableEq γ] {M : Model A} {m d n i j r : Nat} {x : M.W}
  {B : Square γ}
omit [DecidableEq γ] in
theorem invalid (B : Square γ) (f : Letter γ × Letter γ → Prop) [DecidablePred f] (p) :
    p ∈ illegal B f ↔ p ∈ B.pairs ∧ ¬ f p := by simp [illegal]
theorem basics_in (B : Square γ) (d) : basics B d ⊆ jobs B d := by
  intro t h; simp only [jobs,List.mem_append]; exact .inl (.inl (.inl (.inl h)))

abbrev N (m d) := count m d
abbrev Q (B : Square γ) (m d) := big B (N m d)
abbrev U (B : Square γ) (m d) := model B m d
variable (t : Both m d (jobs B d) M x)
include t
theorem steps (a : i < size (N m d)) (b : j < size (N m d)) :
    let k := pack (N m d) i j
    let r := size (N m d+N m d)
    ((k = 0) → (U B m d M).sat ((Q B m d).beginAt k) x) ∧
    (U B m d M).sat (excl (Q B m d) k) x ∧
    (k+1 < r → (U B m d M).sat (two (Q B m d) k [k+1]) x) ∧
    (k = r-1 → (U B m d M).sat (two (Q B m d) k []) x) := by
  have g (u : Task) (h : u ∈ basics B d) := t i a j b u (basics_in B d h)
  have f : lo (N m d) (pack (N m d) i j) = i := lo_pack a _
  have l := hi_pack a j
  have p := pos (N m d)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rw [Tile.first_iff,f,l] at e
    exact (Matches.beginAt B (j:=j) a M x).mp
      (g (.first,.first,(printed B d).beginAt here) List.mem_cons_self e.1 e.2)
  · exact (Matches.unique B (j:=j) a M x).mp
      (g (.any,.any,excl (printed B d) here) (by simp [basics]) trivial trivial)
  · intro e
    by_cases q : i+1 < size (N m d)
    · rw [← right_step q j]
      exact (Matches.moves B (j:=j) a [east] M x).mp
        (g (.step,.any,two (printed B d) here [east]) (by simp [basics]) q trivial)
    · have h : i = size (N m d)-1 := by omega
      have v : j+1 < size (N m d) := by
        by_cases z : j = size (N m d)-1
        · rw [h,z,last_index] at e; omega
        · omega
      rw [← next_row h v]
      exact (Matches.moves B (j:=j) a [wrap] M x).mp
        (g (.last,.step,two (printed B d) here [wrap]) (by simp [basics]) h v)
  · intro e
    rw [Tile.last_iff,f,l] at e
    exact (Matches.moves B (j:=j) a [] M x).mp
      (g (.last,.last,two (printed B d) here []) (by simp [basics]) e.1 e.2)

theorem by_index (a : i < size (N m d+N m d)) :
    let r := size (N m d+N m d)
    ((i = 0) → (U B m d M).sat ((Q B m d).beginAt i) x) ∧
    (U B m d M).sat (excl (Q B m d) i) x ∧
    (i+1 < r → (U B m d M).sat (two (Q B m d) i [i+1]) x) ∧
    (i = r-1 → (U B m d M).sat (two (Q B m d) i []) x) := by
  obtain ⟨p,q⟩ := halves a
  simpa only [unpack] using steps t p q

theorem checks (a : i < size (N m d+N m d)) (b : j < size (N m d+N m d))
    (z : Ban γ) (v : z ∈ (B.game (N m d)).bans) (u : Cond.holds i j z.1) :
    (U B m d M).sat (pairBan (Q B m d) i j z.2.1 z.2.2) x := by
  let n := N m d
  let p := z.2
  obtain ⟨l,r⟩ := halves a
  have g (t' : Task) := t _ l _ r t'
  have h := positive m d
  have q (b : Place) (x' y' : Tag) 
      (e : forbid B d x' y' b p ∈ jobs B d)
      (f : need (size n) (lo n i) x') (o : need (size n) (hi n i) y')
      (w : position n (lo n i) (hi n i) b = j) :
      (U B m d M).sat (pairBan (Q B m d) i j p.1 p.2) x := by
    have d' := (Matches.pair B (j:=hi n i) l b p.1 p.2 M x).mp (g _ e f o)
    rw [unpack,w] at d'; exact d'
  have endp (x' : Tag) (e : endpoint B d x' p ∈ jobs B d)
      (f : need (size n) (lo n i) x') (o : need (size n) (hi n i) x') :
      (U B m d M).sat (pairBan (Q B m d) i j p.1 p.2) x := by
    have d' := (Matches.pair B (j:=hi n i) l here p.1 p.1 M x).mp (g _ e f o)
    change (U B m d M).sat (pairBan _ (pack n (lo n i) (hi n i)) (pack n (lo n i) (hi n i)) _ _) x at d'
    rw [unpack] at d'
    exact fun y e r => d' y e ⟨r.1,r.2.1,r.2.1⟩
  obtain ⟨pair,c⟩ := (B.forbidden ..).mp v
  rcases c with ⟨c,e⟩|⟨c,e⟩|⟨c,e⟩|⟨c,e⟩ <;> rw [c] at u
  · obtain ⟨f,o⟩ := (Cond.horizontal_iff h a b).mp u
    have k : lo n i+1 < size n := by rw [← f]; exact (halves b).1
    apply q east .step .any _ k trivial
    · change pack n ((lo n i+1)%size n) (hi n i) = j
      rw [Nat.mod_eq_of_lt k,← f,o,unpack]
    · simp only [jobs,List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨p,(invalid ..).mpr ⟨pair,e⟩,rfl⟩))))
  · obtain ⟨f,o⟩ := (Cond.vertical_iff h a b).mp u
    have k : hi n i+1 < size n := by rw [← o]; exact (halves b).2
    apply q north .any .step _ trivial k
    · rw [above k,f,← o,unpack]
    · simp only [jobs,List.mem_append]
      exact .inl (.inl (.inr (List.mem_map.mpr ⟨p,(invalid ..).mpr ⟨pair,e⟩,rfl⟩)))
  · obtain ⟨f,o⟩ := (Tile.first_iff ..).mp ((Cond.const_iff _ _ a b).mp u)
    apply endp .first _ f o
    simp only [jobs,List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨p,(invalid ..).mpr ⟨pair,e⟩,rfl⟩))
  · obtain ⟨f,o⟩ := (Tile.last_iff ..).mp ((Cond.const_iff _ _ a b).mp u)
    apply endp .last _ f o
    simp only [jobs,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨p,(invalid ..).mpr ⟨pair,e⟩,rfl⟩)

theorem duties :
    Duties (B.game (N m d)) (N m d+N m d) (U B m d M) x := by
  have p := pos (N m d+N m d)
  exact ⟨(by_index t p).1 rfl,fun _ a => (by_index t a).2.1,
    fun i a => (by_index t (i:=i) (by omega)).2.2.1 a,
    (by_index t (i:=size (N m d+N m d)-1) (by omega)).2.2.2 rfl,
    fun _ a _ b => checks t a b⟩
end IK.Rank.Board
