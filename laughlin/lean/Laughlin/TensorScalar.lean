import Laughlin.TensorAtoms

/-! # Norm of a complex CAR coefficient on a realified Fock space -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}

def scalar (U : Flow S) (z : ℂ) := z.re • (1 : Op E) + z.im • U.J

theorem scalar_apply (U : Flow S) (z : ℂ) (v : E) : scalar U z v =
    z.re • v + z.im • U.J v := rfl

theorem scalar_norm (U : Flow S) (z : ℂ) (v : E) : ‖scalar U z v‖ = ‖z‖ * ‖v‖ := by
  have he : ⟪v,U.J v⟫ = 0 := by linarith only [U.skew v v,real_inner_comm v (U.J v)]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [scalar_apply,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,U.norm_J,real_inner_smul_left,real_inner_smul_right,he,
    mul_pow,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem norm_scalar (U : Flow S) (z : ℂ) : ‖scalar U z‖ = 0 ∨ ‖scalar U z‖ = ‖z‖ := by
  by_cases h : ∀ v : E, v = 0
  · left
    exact norm_eq_zero.mpr (ContinuousLinearMap.ext fun x ↦ h _)
  push Not at h
  obtain ⟨v,hv⟩ := h
  right
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ (scalar_norm U z u).le
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp
  rw [← scalar_norm U z v]
  exact ContinuousLinearMap.le_opNorm _ _

omit [FiniteDimensional ℝ E] in
theorem car_bound (h : ∀ u v, ⟪A u,v⟫ = ⟪u,D v⟫) (hp : ‖plus A D‖ ≤ 1) : ‖A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have he : ⟪v,plus A D v⟫ = ‖D v‖^2 + ‖A v‖^2 := by
    rw [plus,ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,real_inner_comm (A (D v)) v,h (D v) v,← h v (A v),
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hu := (abs_real_inner_le_norm v (plus A D v)).trans
    (mul_le_mul_of_nonneg_left ((plus A D).le_of_opNorm_le hp v) (norm_nonneg _))
  rw [he,one_mul] at hu
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith only [sq_nonneg ‖D v‖,le_trans (le_abs_self _) hu]

end Laughlin.Transport.Orbital
