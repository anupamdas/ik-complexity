import IK.MachineUniform
/-! Instrument the explicit table construction. Words hold a symbol, an
index up to the input length, a cell, or a pointer. Fixed finite controls
and transition lookups cost one operation. Two Cartesian products are
materialised, over letters and pairs of letters. In the initial-row test
we charge a whole linear scan for each candidate tile. -/
namespace IK.Machine.Midpoint
open Tile Resource Profiles
variable {σ : Type} [DecidableEq σ]

structure Output (γ : Type) where
  table : Square γ
  steps : Nat

def rawCost (s n : Nat) :=
  let a := s*(s*s)
  let w := (a+1)*(a*(a+1))
  100*(1+s+s*s+a+(a+1)+a*(a+1)+w+(n+1)+16*(n+1)+w*(16*(n+1)))

def budgetSteps (s n : Nat) :=
  let k := budget s n
  let l := 2*k
  let p := l*l
  rawCost s n + k*(n+100) + 10*(k+l+1) + 10*(l+p+1) + 200*(p+1) + 200*(l+1)

def build (L : Local σ) : Output (Panel σ) :=
  let s := L.symbols.length
  let n := L.input.length
  let raw := (base L).raw
  let cells := raw.filter (fun t => decide (Good L t))
  let letters := cross Prod.mk bits cells
  let pairs := cross Prod.mk letters letters
  let h := pairs.filter (fun z => decide ((base L).Adj z.1 z.2))
  let v := pairs.filter (fun z => decide (Half z.1.2 z.2.2))
  let i := letters.filter (fun z => decide (Local.Begins z))
  let f := letters.filter (fun z => decide (Local.Ends z))
  ⟨⟨cells,h,v,i,f⟩,
    rawCost s n + raw.length*(n+100) +
      10*(cells.length+letters.length+1) + 10*(letters.length+pairs.length+1) +
      200*(pairs.length+1) + 200*(letters.length+1)⟩

theorem built (L : Local σ) : (build L).table = grid L := rfl

theorem build_time (L : Local σ) : (build L).steps ≤ budgetSteps L.symbols.length L.input.length := by
  let s := L.symbols.length
  let n := L.input.length
  let k := budget s n
  have a : (base L).raw.length = k := by
    simp [Local.raw,Local.windows,Local.extras,show masks.length = 16 from rfl,base,
      cross_length,k,s,n,budget,Local.bound]
  have b : (cells L).length ≤ k := tile_bound L
  have c : (letters L).length ≤ 2*k := by
    rw [letters,cross_length]; exact Nat.mul_le_mul_left 2 b
  have d : (pairs L).length ≤ (2*k)*(2*k) := by
    rw [pairs,cross_length]; exact Nat.mul_le_mul c c
  change rawCost s n + (base L).raw.length*(n+100) + 10*((cells L).length+(letters L).length+1) +
    10*((letters L).length+(pairs L).length+1) + 200*((pairs L).length+1) +
      200*((letters L).length+1) ≤ _
  rw [a]
  unfold budgetSteps
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add b c))))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add c d))))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ d))) (Nat.mul_le_mul_left _ (Nat.succ_le_succ c))

theorem poly {s n : Nat → Nat} (a : Polynomial s) (b : Polynomial n) :
    Polynomial (fun i => budgetSteps (s i) (n i)) := by
  have one := Polynomial.const 1
  have two := Polynomial.const 2
  have ten := Polynomial.const 10
  have z := Polynomial.const 100
  have zz := Polynomial.const 200
  have l := a.mul a
  have f := a.mul l
  have q := f.add one
  have u := f.mul q
  have w := q.mul u
  have h := b.add one
  have g := (Polynomial.const 16).mul h
  have r := w.mul g
  have raw := z.mul (((((((((one.add a).add l).add f).add q).add u).add w).add h).add g).add r)
  have t := two.mul r
  have p := t.mul t
  have head := (raw.add (r.mul (b.add z))).add (ten.mul ((r.add t).add one))
  exact ((head.add (ten.mul ((t.add p).add one))).add (zz.mul (p.add one))).add (zz.mul (t.add one))
end IK.Machine.Midpoint
