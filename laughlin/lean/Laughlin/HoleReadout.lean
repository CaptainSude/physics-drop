import Laughlin.HoleSupport

/-! # Deleting the unused orbital preserves all Hilbert norms -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}

def shrink (n : ℕ) : Space (n+1) →ₗ[ℝ] Space n where
  toFun w := WithLp.toLp 2 (fun I ↦ w (shift I))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shrink_apply (w : Space (n+1)) (I) : shrink n w I = w (shift I) := rfl

theorem shrink_erase (i : Fin n) (w : Space (n+1)) :
    shrink n (erase i.succ w) = erase i (shrink n w) := by
  apply PiLp.ext
  intro I
  simp only [shrink_apply,erase_apply,shift_mem,shift_sgn]
  rw [shift_insert i I]

theorem shrink_isometry {w : Space (n+1)} (hw : EmptyMode w) :
    ‖shrink n w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,norm_sq]
  let f : Occupation n ↪ Occupation (n+1) := ⟨shift,shift_inj⟩
  trans ∑ I ∈ univ.map f, ‖w I‖^2
  · rw [sum_map]; rfl
  refine sum_subset (subset_univ _) ?_
  intro I _ hi
  have h : 0 ∈ I := by
    by_contra hn
    obtain ⟨J,rfl⟩ := shift_range I hn
    exact hi (mem_map.mpr ⟨J,mem_univ _,rfl⟩)
  rw [hw I h,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem shift_onto (w : Space n) :
    ∃ v : Space (n+1), EmptyMode v ∧ shrink n v = w := by
  let v : Space (n+1) := WithLp.toLp 2 (Function.extend shift (fun I ↦ w I) 0)
  refine ⟨v,?_,PiLp.ext fun I ↦ shift_inj.extend_apply (fun J ↦ w J) 0 I⟩
  intro I hi
  have hn : ¬∃ J, shift J = I := by
    rintro ⟨J,rfl⟩
    exact shift_omits J hi
  exact Function.extend_apply' (f := shift) (fun J ↦ w J) 0 I hn

end Laughlin.Occupied
