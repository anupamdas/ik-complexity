import IK.GridCodeMap
/-!
The binary input has fields for m, the rank d, and five tables.
Each unary field is terminated by zero. A list is the concatenation
of its length-prefixed items. A letter pairs a one-bit word with a
tile name. A neighbouring pair contains two such letters. Tables
are paired to the right in tile, horizontal, vertical, initial and
final order. Re-encoding checks all delimiters, lengths and tags.
-/
namespace IK.GridCode
open Resource Resource.Stack.Code Dict Emit
open Tile (Letter Square)
open Resource.Stack (Word)

def readN : Nat → Word → List Word
 | 0,_ => []
 | n+1,w => if w = [] then [] else left w :: readN n (right w)
def words (w : Word) := readN w.length w

theorem readN_pack (l : List Word) (n) (h : (pack l).length ≤ n) :
    readN n (pack l) = l := by
  induction l generalizing n with
  | nil => cases n <;> simp [pack,readN]
  | cons a l ih =>
    have u : pack (a::l) ≠ [] := by simp [Sel.packed_empty]
    rw [pack,pair_length] at h
    cases n with
    | zero => omega
    | succ n => rw [readN,if_neg u,pack,left_pair,right_pair,ih _ (by omega)]

@[simp] theorem words_pack (l : List Word) : words (pack l) = l :=
  readN_pack _ _ (Nat.le_refl _)

def toLetter (s : Word) : Letter Word := (decide (left s = [true]),right s)
def toPair (s : Word) := (toLetter (left s),toLetter (right s))

@[simp] theorem read_letter (x) : toLetter (Mid.letter id x) = x := by
  rcases x with ⟨b,w⟩
  cases b <;> simp [toLetter,Mid.letter,Mid.productCode,Mid.sign]
@[simp] theorem read_double (x) : toPair (Mid.duo id x) = x := by
  rcases x with ⟨a,b⟩
  simp [toPair,Mid.duo,Mid.productCode,read_letter]

def listD (l : List (Letter Word × Letter Word)) := pack (l.map (Mid.duo id))
def listL (l : List (Letter Word)) := pack (l.map (Mid.letter id))
def board (S : Square Word) :=
  pair (pack S.tiles) (pair (listD S.horizontal)
    (pair (listD S.vertical) (pair (listL S.initial) (listL S.final))))

def fromD (s : Word) := (words s).map toPair
def fromL (s : Word) := (words s).map toLetter

@[simp] theorem read_D (l) : fromD (listD l) = l := by
  simp [fromD,listD,List.map_map,Function.comp_def]
@[simp] theorem read_L (l) : fromL (listL l) = l := by
  simp [fromL,listL,List.map_map,Function.comp_def]

def parse (s : Word) : Square Word :=
  ⟨words (left s),fromD (left (right s)),fromD (left (right (right s))),
    fromL (left (right (right (right s)))),fromL (right (right (right (right s))))⟩

@[simp] theorem parse_board (S) : parse (board S) = S := by
  simp [parse,board]

def base (s : Word) := (field s).length
def rank (s : Word) := (field (rest s)).length
def table (s : Word) := parse (rest (rest s))
def encode (m d : Nat) (S) := frame m (frame d (board S))

@[simp] theorem base_read (m d S) : base (encode m d S) = m := by simp [base,encode]
@[simp] theorem rank_read (m d S) : rank (encode m d S) = d := by simp [rank,encode]
@[simp] theorem table_read (m d S) : table (encode m d S) = S := by simp [table,encode]

def Well (s : Word) :=
  encode (base s) (rank s) (table s) = s ∧ 2 ≤ base s ∧ 1 ≤ rank s ∧ Admissible (table s)

/-- d is the actual rank from the statement of the game. The Lean
predicate Square.wins uses the logarithm of the side as argument. -/
def uniform (s : Word) := Well s ∧ (table s).wins (Profiles.tower (base s) (rank s-1))
def fixed (d : Nat) (s : Word) := rank s = d ∧ uniform s

theorem encoded {m d S} (p : 2 ≤ m) (q : 1 ≤ d) (h : Admissible S) :
    uniform (encode m d S) ↔ S.wins (Profiles.tower m (d-1)) := by
  simp [uniform,Well,p,q,h]

theorem fixed_encoded {m d S} (p : 2 ≤ m) (q : 1 ≤ d) (h : Admissible S) :
    fixed d (encode m d S) ↔ S.wins (Profiles.tower m (d-1)) := by
  rw [fixed,rank_read,encoded p q h]; simp

theorem side (s) (p : Well s) :
    Tile.size (Profiles.tower (base s) (rank s-1)) = Profiles.tower (base s) (rank s) := by
  have t := p.2.2.1
  cases e : rank s with
  | zero => rw [e] at t; omega
  | succ n => rfl
end IK.GridCode
