import IK.Routing
/-! Closure of the machine upper bounds under the verified programs and
the depth-one reflexivisation transducer. -/
namespace IK.Resource.Transduce
open F Input Stack Stack.Code Stack.Code.Dict Emit

def reflex (z : Word) :=
  let w := right z
  let t := tag w
  if t = [false,false,false] then w else
  if t = [true,false,true] then [false,true,false] ++ (body w ++ t) else
  if t = [true,true,false] then [false,true,true] ++ (body w ++ t) else t

theorem poly_reflex : Poly reflex := by
  have t := Realizes.identity.snd.compose (d:=0) tag_poly
  have p := (Realizes.identity.snd.compose body_poly).append t
  exact ifEq t (.const _) Realizes.identity.snd
    (ifEq t (.const _) ((Realizes.const _).append p)
      (ifEq t (.const _) ((Realizes.const _).append p) t))

theorem reflex_ok (a : Formula) (d) (h : a.md ≤ 1) :
    (trace d a).flatMap (fun p => reflex (record p)) = bits (addLoops a) := by
  induction a generalizing d with
  | atom x | bot => simp [trace,reflex,record,bits,tag,addLoops]
  | conj a b i j | disj a b i j | impl a b i j =>
    simp only [F.md,Nat.max_le] at h
    simp only [trace,List.flatMap_append,List.flatMap_cons,i _ h.1,j _ h.2,addLoops]
    simp [reflex,record,tag,bits,List.append_assoc]
  | box a i | dia a i =>
    have u : a.md = 0 := by simp only [F.md] at h; omega
    simp only [trace,List.flatMap_cons,i _ (by omega),addLoops,loops_zero a u]
    simp [reflex,record,tag,bits,body,List.append_assoc]

def reflexive (J : Logic) (w : Word) : Word :=
  if Scan.within 1 w = [] then [] else if J = .s4 then sweep reflex w else w

theorem prog (J) : Poly (reflexive J) := by
  apply (Scan.poly_within 1).ifNil (.const [])
  cases J
  · exact Realizes.identity
  · exact Realizes.identity
  · exact sweep_poly poly_reflex

theorem forward (J v w) : Fragment v 1 (reflexive J w) ↔ Writer.Target J v 1 w := by
  by_cases e : Scan.within 1 w = []
  · rw [reflexive,if_pos e]
    apply iff_of_false (Classification.missing_target .k v 1)
    rintro ⟨a,rfl,m,_⟩
    exact (Scan.check_spec _ 1).mpr ⟨a,(canonical_iff ..).mpr rfl,m⟩ e
  obtain ⟨a,r,h⟩ := (Scan.check_spec w 1).mp e
  obtain rfl := (canonical_iff ..).mp r
  have u : reflexive J (bits a) = bits (translate J a) := by
    rw [reflexive,if_neg e]
    cases J
    · rfl
    · rfl
    · exact (sweep_eq a reflex).trans (reflex_ok a _ h)
  obtain ⟨t,g,_⟩ := translated J a h
  rw [u]
  simp [Fragment,Writer.Target,Input.unique,t,g,h]

theorem pre_space {L : Resource.Binary} {f : Word → Word} {d} (v : Bool)
    (a : Poly f) (p : ∀ w, Fragment v d (f w) ↔ L w) : ExponentialSpace d L := by
  have u := a.comp (Arena.Program.padded_input d)
  rw [Nat.zero_add] at u
  cases v
  · apply (Arena.Program.game_space d).padded u
    intro w
    simp only [left_pair,right_pair,length_ones]
    exact (Arena.game_iff _ _ _ (Nat.le_refl _)).trans (p w)
  · have t := (PD.eq (Realizes.identity.fst.compose (Scan.poly_within d)) (Realizes.const [])).not
    apply (t.space.and (Arena.Program.game_space d).not).padded u
    intro w
    simp only [id,left_pair,right_pair,length_ones]
    exact (Arena.valid_iff _ _ _ (Nat.le_refl _)).trans (p w)

theorem one (J v) : ExponentialSpace 1 (Writer.Target J v 1) :=
  pre_space v (prog J) (forward J v)
end IK.Resource.Transduce
