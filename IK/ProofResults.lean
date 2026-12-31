import IK.ProofSupport
import IK.ProofLyndon
import IK.Stock
import IK.Permanent
import IK.Descriptors
/-! Theorems for the concrete IPC iteration. These statements have
no interpolation premises. The algorithm for the interpolants aims
at correctness, not efficient evaluation. -/
namespace IK.Established
open F Round IPC Polarity Types
variable {α : Type} [DecidableEq α] {S : List (F α)} {a : F α} {r : Nat}

def stage (b : Bool) (S : List (F α)) (r : Nat) :=
  E (Uniform.pitts (F α)) b S r

theorem unrolling (b : Bool) (S : List (F α)) (d : F (F α)) (m : d.md = 0) (r) :
    Ent (stage b S r) d ↔ Valid .k (impl (theta (delta b S) r) d) :=
  IPC.unroll _ b S d m r

theorem cutoff (d : a.md ≤ r) : Ent (stage false a.subs r) (sharp a) ↔ Valid .k a :=
  cutoff_k _ d

theorem exact (d r : Nat) :
    Ent (stage false (Round.iter d).subs r) (sharp (Round.iter d)) ↔ d ≤ r :=
  IPC.sharp_budget _ d r

theorem plateau (cl : ∀ a ∈ S, a.subs ⊆ S) (bound : ∀ a ∈ S, a.md ≤ r) (k) :
    Ent (stage false S r) (stage false S k) :=
  IPC.plateau _ S cl r bound k

theorem eventual (a : F α) : Valid .k4 a ↔ ∃ r, Ent (stage true a.subs r) (sharp a) :=
  eventual_k4 _ a

theorem flattened (S : List (F α)) (a : F α) (r) :
    Ent (stage true S r) (sharp a) ↔ Ent (stage true (update S) r) (sharp (flatten S a)) :=
  flatten_every_round _ _ S a r

omit [DecidableEq α] in
theorem twenty {c p} (heads : Heads S [c,p]) (ha : a.subs ⊆ S) :
    Valid .k4 a ↔ Succeeds true S a 20 :=
  twenty_test (Uniform.arbitrary _) (Polarity.lyndon _) heads ha

theorem terminal {H : List (F α)} {k} (heads : Heads S H)
    (test : ∀ c ∈ H, ∃ b, Terminal (Uniform.pitts (F α)) S k c b) :
    ∃ r, k ≤ r ∧ r ≤ k + (H.map (terminalCharge H.length)).sum ∧
      Stable (Uniform.pitts (F α)) S r :=
  terminal_bound (Polarity.lyndon S) heads test
end IK.Established
