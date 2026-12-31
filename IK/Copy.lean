import IK.Theory
/-! Copying only the selected letters (including pairs with reused names). -/
namespace IK
open IPC F
variable {α σ : Type}
theorem copy_letters (M : Model α) (w : M.W) (Y : F α) (f g : σ → α)
    (toTarget : ∀ i, M.sat (impl (atom (f i)) (box (impl Y (atom (g i))))) w)
    (toSource : ∀ i, M.sat (impl (dia (conj Y (atom (g i)))) (atom (f i))) w)
    (a : F σ) (z : a.md = 0) {x y} (l : M.le w x) (r : M.R x y) (t : M.sat Y y) :
    M.sat (a.rename f) x ↔ M.sat (a.rename g) y := by
  rw [rename_sat,rename_sat]
  have e : (view M f).sat a x ↔ (view M g).sat (a.rename id) y := by
    apply ipc_transfer (view M f) (view M g) (fun u v => M.le w u ∧ M.R u v ∧ M.sat Y v)
      id _ _ _ a z ⟨l,r,t⟩
    · rintro u v u' ⟨wu,uv,tv⟩ uu
      obtain ⟨v',s,m⟩ := M.forth uv uu
      exact ⟨v',⟨M.trans wu uu,s,M.persist _ m tv⟩,m⟩
    · rintro u v v' ⟨wu,uv,tv⟩ vv
      obtain ⟨u',s,m⟩ := M.back uv vv
      exact ⟨u',⟨M.trans wu m,s,M.persist _ vv tv⟩,m⟩
    · rintro u v ⟨wu,uv,tv⟩ i
      exact ⟨fun hp => toTarget i u wu hp u (M.refl u) v uv v (M.refl v) tv,
        fun hv => toSource i u wu ⟨v,uv,tv,hv⟩⟩
  have same : a.rename id = a := by
    clear e z
    induction a <;> simp [F.rename, *]
  rwa [same] at e
end IK
