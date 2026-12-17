import Laughlin.LiftAngle

/-! # The lifted vector has unit norm and velocity perpendicular to its complex line -/
noncomputable section
namespace Laughlin.Transport
open Real MeasureTheory Dynamics
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {f : ℝ → E} {t : ℝ}

namespace Flow
variable (U : Flow S)

theorem preserves (u : ℝ) (x y : E) : ⟪U.R u x,U.R u y⟫ = ⟪x,y⟫ := by
  rw [U.R_adj,U.R_group,neg_add_cancel,U.R_zero]

theorem polar (u : ℝ) (x : E) : U.J (U.R u x) = U.R u (U.J x) := by
  rw [U.apply_R,map_add,map_smul,map_smul,U.apply_R]

theorem lift_norm (f : ℝ → E) (t : ℝ) : ‖U.lift f t‖ = ‖f t‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,lift,U.preserves]

theorem lift_deriv (hf : ContDiff ℝ 2 f) (t : ℝ) :
    deriv (U.lift f) t =
      U.velocity f t • U.J (U.lift f t) + U.R (U.angle f t) (deriv f t) := by
  have hr (s) : HasDerivAt U.R (U.J * U.R s) s := by
    simpa only [one_mul,one_smul] using U.first 1 s
  have hd := ((hr (U.angle f t)).scomp t (U.angle_deriv hf t)).clm_apply
    ((hf.differentiable (by norm_num) t).hasDerivAt)
  exact hd.deriv

theorem lift_horizontal (hf : ContDiff ℝ 2 f) (hu : ∀ t, ‖f t‖ = 1) (t : ℝ) :
    ⟪U.J (U.lift f t),deriv (U.lift f) t⟫ = 0 := by
  rw [U.lift_deriv hf,inner_add_right,real_inner_smul_right,U.unitary,
    real_inner_self_eq_norm_sq,U.lift_norm,hu,one_pow,mul_one,lift,U.polar,U.preserves,
    velocity,neg_add_cancel]

theorem lift_radial (hf : ContDiff ℝ 2 f) (hu : ∀ t, ‖f t‖ = 1) (t : ℝ) :
    ⟪U.lift f t,deriv (U.lift f) t⟫ = 0 := by
  have h := ((U.lift_smooth hf).differentiable (by norm_num) t).hasDerivAt
  have hd := inner_deriv h h
  simp only [real_inner_self_eq_norm_sq,U.lift_norm,hu,one_pow] at hd
  have he := hd.unique (hasDerivAt_const t _)
  rw [real_inner_comm (U.lift f t)] at he
  linarith only [he]

end Flow
end Laughlin.Transport
