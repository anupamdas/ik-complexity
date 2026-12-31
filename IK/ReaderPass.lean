import IK.ReaderCone
/-! Relative double negation as a demand for a future still omitting
the private flag. These statements quantify over arbitrary readers. -/
namespace IK.Reader
open F Select Samples
variable {α β γ ι σ : Type} {M : Model α} {w : M.W}
  {I Z E E' K' τ D : F α} {V : γ → F α} {J : List (γ × γ)}

def test (k t d : F α) := box (impl k (impl (impl d t) t))
def pass (j : List (γ × γ)) (i z : F α) (v : γ → F α) (l r : F α) :=
  someF j (fun p => conj (allOf i z l (v p.1)) (allOf i z r (v p.2)))

theorem demand :
    M.sat (test K' τ D) w ↔
      ∀ x, M.le w x → ∀ y, M.R x y → M.sat K' y → ¬M.sat τ y →
        ∃ v, M.le y v ∧ M.sat D v ∧ ¬M.sat τ v := by
  constructor
  · intro h x l y r t n
    exact fail_imp (fun g => n (h x l y r y (M.refl y) t y (M.refl y) g))
  · intro h x l y r u a k v b g
    apply Classical.byContradiction
    intro n
    obtain ⟨z,s,p⟩ := M.back r (M.trans a b)
    obtain ⟨d,e,f,q⟩ := h z (M.trans l p) v s (M.persist _ b k) n
    exact q (g d e f)

theorem refused {x y : M.W} {u v : γ}
    (l : M.le w x) (r : M.le w y)
    (a : live M I Z x) (b : live M I Z y)
    (m : M.sat E x) (n : M.sat E' y)
    (f : ∀ i, M.sat (V i) x → i = u) (g : ∀ i, M.sat (V i) y → i = v)
    (bad : (u,v) ∉ J) : ¬ M.sat (pass J I Z V E E') w := by
  intro t
  obtain ⟨⟨i,j⟩,h,s,q⟩ := some_sat.mp t
  exact bad (by rwa [← f i (Samples.test.mp s x l a m),← g j (Samples.test.mp q y r b n)])

theorem accepted {u v : γ}
    (good : (u,v) ∈ J)
    (f : ∀ x, M.le w x → live M I Z x → M.sat E x → M.sat (V u) x)
    (g : ∀ x, M.le w x → live M I Z x → M.sat E' x → M.sat (V v) x) :
    M.sat (pass J I Z V E E') w :=
  some_sat.mpr ⟨(u,v),good,Samples.test.mpr f,Samples.test.mpr g⟩

/-- The lower call supplies a future where the two matches select a
genuine adjacent pair, or where the upper level has no live samples.
The representation certificate itself is transferred by modal copying. -/
theorem survives {f g : σ → α} (cert : F σ) (pure : cert.md = 0)
    (rep : M.sat (cert.rename f) w)
    (toTarget : ∀ i, M.sat (impl (atom (f i)) (box (impl K' (atom (g i))))) w)
    (toSource : ∀ i, M.sat (impl (dia (conj K' (atom (g i)))) (atom (f i))) w)
    (word : ι → γ) (next : ι → ι → Prop) (addr : ι → F α)
    (allowed : ∀ i j, next i j → (word i,word j) ∈ J)
    (nonempty : ∃ p, p ∈ J)
    (read : ∀ z, M.sat (cert.rename g) z → live M I Z z → ∀ i,
      M.sat (addr i) z → M.sat (V (word i)) z)
    (collect : ∀ x, M.le w x → ∀ y, M.R x y → M.sat K' y → ¬M.sat τ y → M.sat (cert.rename g) y →
      ∃ v, M.le y v ∧ ¬M.sat τ v ∧
        ((∀ z, M.le v z → ¬live M I Z z) ∨ ∃ i j, next i j ∧
          ∀ z, M.le v z → live M I Z z →
            (M.sat E z → M.sat (addr i) z) ∧ (M.sat E' z → M.sat (addr j) z))) :
    M.sat (test K' τ (pass J I Z V E E')) w := by
  apply demand.mpr
  intro x l y r k n
  have t := (copy_letters M w K' f g toTarget toSource cert pure l r k).mp (M.persist _ l rep)
  obtain ⟨v,e,q,s⟩ := collect x l y r k n t
  refine ⟨v,e,?_,q⟩
  rcases s with z|⟨i,j,a,m⟩
  · obtain ⟨⟨p,u⟩,h⟩ := nonempty
    exact accepted (u:=p) (v:=u) h (fun x g b => (z x g b).elim)
      (fun x g b => (z x g b).elim)
  · exact accepted (allowed i j a)
      (fun x g b c => read _ (M.persist _ (M.trans e g) t) b i ((m _ g b).1 c))
      (fun x g b c => read _ (M.persist _ (M.trans e g) t) b j ((m _ g b).2 c))
end IK.Reader
