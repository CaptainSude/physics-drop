import Mathlib.Analysis.ODE.PicardLindelof
import Laughlin.AssemblyLimit

/-! # A bounded extension for the Schrödinger vector field -/
noncomputable section
namespace Laughlin.Dynamics.Unitary
open MeasureTheory Set Filter
open scoped RealInnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E →L[ℝ] E} {x y : E} {t K : ℝ}

def saturate (x : E) := (2 / (1+‖x‖)) • x

omit [InnerProductSpace ℝ E] in
theorem factor (x : E) : 0 < 1+‖x‖ := by positivity

theorem fixed (h : ‖x‖ = 1) : saturate x = x := by
  rw [saturate,h,one_add_one_eq_two,div_self (by norm_num),one_smul]

theorem size (x : E) : ‖saturate x‖ ≤ 2 := by
  rw [saturate,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (factor _)]
  linarith only

omit [InnerProductSpace ℝ E] in
private theorem control (x y : E) :
    |2 / (1+‖x‖) - 2 / (1+‖y‖)| * ‖y‖ ≤ 2 * ‖x-y‖ := by
  have he : 2 / (1+‖x‖) - 2 / (1+‖y‖) = 2*(‖y‖-‖x‖)/((1+‖x‖)*(1+‖y‖)) := by
    field_simp
    ring
  have hd : ‖y‖ ≤ (1+‖x‖)*(1+‖y‖) := by
    nlinarith only [norm_nonneg x,mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  rw [he,abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_pos (mul_pos (factor _) (factor _)),div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (factor _) (factor _)),abs_sub_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num))
    hd (norm_nonneg y) (by positivity)

theorem lipschitz (x y : E) : ‖saturate x - saturate y‖ ≤ 4 * ‖x-y‖ := by
  rw [saturate,saturate,← sub_add_sub_cancel _ ((2 / (1+‖x‖)) • y) _,← smul_sub,← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ 2 / (1+‖x‖) by positivity),
    Real.norm_eq_abs]
  have he : 2/(1+‖x‖) ≤ 2 := (div_le_iff₀ (factor _)).mpr (by linarith [norm_nonneg x])
  linarith only [control x y,mul_le_mul_of_nonneg_right he (norm_nonneg (x-y))]

end Laughlin.Dynamics.Unitary
