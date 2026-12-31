import IK.Core
/-! Semantic ingredients in §§5–6. Everything in this file is stated
for arbitrary finite or infinite Fischer Servi frames. -/
namespace IK
open F
variable {α β : Type} {M : Model α}

theorem fail_imp {x : M.W} {a b : F α} (e : ¬ M.sat (impl a b) x) :
    ∃ y, M.le x y ∧ M.sat a y ∧ ¬M.sat b y := by
  apply Classical.byContradiction
  intro h
  exact e fun y l p => Classical.byContradiction fun q => h ⟨y,l,p,q⟩

theorem fail_box {x : M.W} {a : F α} (e : ¬M.sat (box a) x) :
    ∃ u v, M.le x u ∧ M.R u v ∧ ¬M.sat a v := by
  apply Classical.byContradiction
  intro h
  exact e fun y l z p => Classical.byContradiction fun q => h ⟨y,z,l,p,q⟩

structure Call (α : Type) where
  tag : F α
  start : F α
  spent : F α
  complete : F α
  qual : F α
  duty : F α
  rep : F α

namespace Call
variable (c : Call α)

def laws (t : F α) : F α :=
  conj (impl (box (impl c.tag c.start)) t)
    (conj (impl t (box (impl c.tag c.spent)))
      (box (impl c.tag (impl (conj c.complete c.qual) (disj c.spent c.duty)))))

def available (M : Model α) (x : M.W) :=
  ∃ y, M.R x y ∧ M.sat c.tag y ∧ M.sat c.rep y ∧ M.sat c.duty y

def attainable (M : Model α) (w : M.W) :=
  ∀ x, M.le w x → ∀ y, M.R x y → M.sat c.tag y → ¬M.sat c.start y →
    ∃ z, M.le y z ∧ M.sat c.complete z ∧ M.sat c.qual z ∧
      ¬M.sat c.spent z ∧ M.sat c.rep z

theorem preserve {x u : M.W} (l : M.le x u) (h : c.available M x) :
    c.available M u := by
  obtain ⟨y,e,t,p,q⟩ := h
  obtain ⟨v,r,k⟩ := M.forth e l
  exact ⟨v,r,M.persist _ k t,M.persist _ k p,M.persist _ k q⟩

theorem obtain_one {t : F α} {w x : M.W}
    (l : M.le w x) (nt : ¬M.sat t x) (laws : M.sat (c.laws t) w)
    (can : c.attainable M w) : ∃ u, M.le x u ∧ ¬M.sat t u ∧ c.available M u := by
  have nb : ¬M.sat (box (impl c.tag c.start)) x := fun h => nt (laws.1 x l h)
  obtain ⟨a,b,xa,ab,p⟩ := fail_box nb
  obtain ⟨v,bv,tag,q⟩ := fail_imp p
  obtain ⟨y,yv,ay⟩ := M.back ab bv
  have xy := M.trans xa ay
  obtain ⟨z,vz,h,k,d,r⟩ := can y (M.trans l xy) v yv tag q
  obtain ⟨u,uz,yu⟩ := M.back yv vz
  have xu := M.trans xy yu
  have wu := M.trans l xu
  have g := M.persist _ vz tag
  have good : ¬ M.sat t u := fun h => d
    (laws.2.1 u wu h u (M.refl _) z uz z (M.refl _) g)
  have f := laws.2.2 u wu z uz z (M.refl _) g z (M.refl _) ⟨h,k⟩
  exact ⟨u,xu,good,z,uz,g,r,Or.resolve_left f d⟩

/-- Lemma 6.1. Several calls may have the same tag and different prescribed words. -/
theorem collect {t : F α} {w : M.W} (l : List (Call α)) (nt : ¬M.sat t w)
    (h : ∀ c ∈ l, M.sat (c.laws t) w ∧ c.attainable M w) :
    ∃ u, M.le w u ∧ ¬M.sat t u ∧ ∀ x, M.le u x → ∀ c ∈ l, c.available M x := by
  induction l with
  | nil => exact ⟨w,M.refl _,nt,by simp⟩
  | cons c l ih =>
    obtain ⟨v,wv,g,q⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    obtain ⟨p,r⟩ := h c (by simp)
    obtain ⟨u,vu,b,a⟩ := c.obtain_one wv g p r
    refine ⟨u,M.trans wv vu,b,?_⟩
    intro x ux d hd
    rcases List.mem_cons.mp hd with rfl | m
    · exact preserve _ ux a
    · exact q x (M.trans vu ux) d m
end Call

namespace Samples
def allOf (I Z E D : F α) := impl (conj I E) (disj Z D)
def onLive (I Z D : F α) := allOf I Z top D
def live (M : Model α) (I Z : F α) (y : M.W) := M.sat I y ∧ ¬M.sat Z y
theorem test {x : M.W} {I Z E D : F α} :
    M.sat (allOf I Z E D) x ↔
      ∀ y, M.le x y → live M I Z y → M.sat E y → M.sat D y := by
  constructor
  · intro h y l p e
    exact Or.resolve_left (h y l ⟨p.1,e⟩) p.2
  · intro h y l p
    by_cases z : M.sat Z y
    · exact .inl z
    · exact .inr (h y l ⟨p.1,z⟩ p.2)
theorem replace_test {x : M.W} {I Z E H D : F α}
    (agree : ∀ y, M.le x y → live M I Z y → (M.sat E y ↔ M.sat H y)) :
    M.sat (allOf I Z E D) x ↔ M.sat (allOf I Z H D) x := by
  rw [test,test]
  exact ⟨fun h y l p e => h y l p ((agree y l p).mpr e),
    fun h y l p e => h y l p ((agree y l p).mp e)⟩

def well (I Z J K E : F α) (B : Bool → F α) :=
  conj (onLive J K (disj (allOf I Z E (B false)) (allOf I Z E (B true))))
    (impl (conj J (allOf I Z E bot)) K)

variable {I Z J K : F α} {x : M.W} {B : Bool → F α} {code : β → F α}
def Represents (M : Model α) (x : M.W) (I Z : F α) (code : β → F α)
    (B : Bool → F α) (w : β → Bool) :=
  ∀ i, M.sat (allOf I Z (code i) (B (w i))) x

theorem samples_exist {E : F α} (h : M.sat (well I Z J K E B) x)
    (p : live M J K x) :
    ∃ y, M.le x y ∧ live M I Z y ∧ M.sat E y := by
  apply Classical.byContradiction
  intro e
  apply p.2 (h.2 x (M.refl _) ⟨p.1,?_⟩)
  exact test.mpr (fun y l v q => e ⟨y,l,v,q⟩)

/-- The positive-rank induction step of the address comparison lemma. -/
theorem unique_address (p : live M J K x)
    (h : ∀ i, M.sat (well I Z J K (code i) B) x)
    (excl : ∀ y, M.le x y → live M I Z y → ∀ b c, M.sat (B b) y → M.sat (B c) y → b = c) :
    ∃ w, Represents M x I Z code B w ∧ ∀ v, Represents M x I Z code B v → w = v := by
  have uniform : ∀ i, ∃ b, M.sat (allOf I Z (code i) (B b)) x := by
    intro i
    rcases Or.resolve_left ((h i).1 x (M.refl x) ⟨p.1,M.always⟩) p.2 with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  obtain ⟨w,hw⟩ := Classical.skolem.mp uniform
  refine ⟨w,hw,?_⟩
  intro v hv
  funext i
  obtain ⟨y,l,q,e⟩ := samples_exist (h i) p
  exact excl y l q _ _ (test.mp (hw i) y l q e) (test.mp (hv i) y l q e)

def matchBits (I Z : F α) (B W : Bool → F α) :=
  onLive I Z (disj (conj (B false) (W false)) (conj (B true) (W true)))

theorem comparison (W : Bool → F α) (w : β → Bool)
    (total : ∀ y, M.le x y → live M I Z y → ∃ i, M.sat (code i) y)
    (agree : ∀ y, M.le x y → live M I Z y → ∀ i, M.sat (code i) y →
       ∀ b, M.sat (W b) y ↔ w i = b) :
    M.sat (matchBits I Z B W) x ↔ Represents M x I Z code B w := by
  unfold matchBits onLive
  rw [test]
  constructor
  · intro h i
    apply test.mpr
    intro y l q e
    rcases h y l q M.always with ⟨f,g⟩ | ⟨f,g⟩
    · rw [(agree y l q i e false).mp g]; exact f
    · rw [(agree y l q i e true).mp g]; exact f
  · intro h y l q _
    obtain ⟨i,e⟩ := total y l q
    have f := test.mp (h i) y l q e
    cases t : w i with
    | false => rw [t] at f; exact .inl ⟨f,(agree y l q i e false).mpr t⟩
    | true => rw [t] at f; exact .inr ⟨f,(agree y l q i e true).mpr t⟩
end Samples
end IK
