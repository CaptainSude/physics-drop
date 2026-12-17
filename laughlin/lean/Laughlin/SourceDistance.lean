import Laughlin.RowKernel

/-! # From the squared-operator formulation to the distance formulation -/
noncomputable section
namespace Laughlin.Occupied.Source
open Finset Real
open scoped RealInnerProductSpace
variable {n q i b : ℕ}

theorem distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : E →ₗ[ℝ] E) (F : Submodule ℝ E)
    (sym : ∀ x y, ⟪x,D y⟫ = ⟪D x,y⟫)
    (pos : ∀ x, 0 ≤ ⟪x,D x⟫) (ker : ∀ x, D x = 0 → x ∈ F)
    (g : ∀ x, 1/25 * ⟪x,D x⟫ ≤ ⟪x,D (D x)⟫) (x : E) :
    defect F x ^ 2 ≤ 25 * ⟪x,D x⟫ := by
  let K := LinearMap.range D
  have hu := K.sub_starProjection_mem_orthogonal x
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp (K.starProjection_apply_mem x)
  rw [← hv] at hu
  have hw : x - D v ∈ F := by
    apply ker
    apply ext_inner_left ℝ
    intro z
    rw [inner_zero_right,sym]
    exact hu _ (LinearMap.mem_range.mpr ⟨z,rfl⟩)
  have hl := defect_le hw x
  rw [sub_sub_cancel] at hl
  apply (pow_le_pow_left₀ (show 0 ≤ defect F x from norm_nonneg _) hl 2).trans
  have hg := g v
  rw [sym v (D v),real_inner_self_eq_norm_sq] at hg
  have ho := hu (D v) (LinearMap.mem_range.mpr ⟨v,rfl⟩)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at ho
  have hp := pos (v - (25:ℝ) • x)
  rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left,inner_sub_right,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,sym v x,
    real_inner_comm (D v) x] at hp
  linarith only [hg,hp,ho]

end Laughlin.Occupied.Source
