import Laughlin.PolarIntegral

/-! # The isometric polynomial realization of a charge sector -/
noncomputable section
namespace Laughlin.Occupied.Polar
open MeasureTheory Real Finset Chart
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {n m q k j : ℕ} {i l : Fin (q+1)} {w : Space (q+1)}
  {μ : Measure ℂ} (M : Rim.Moments μ q) (D : Rim.Radial μ)
open Tracer
variable [IsProbabilityMeasure μ]

def count (n : ℕ) := √(n.factorial:ℝ)

theorem count_pos (n : ℕ) : 0 < count n :=
  sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

theorem count_square (n : ℕ) : count n ^ 2 = n.factorial :=
  sq_sqrt (Nat.cast_nonneg _)

def evaluation (q n : ℕ) := (count n)⁻¹ • Cut.chart q n

theorem evaluated (w : Space (q+1)) (z : Config n) :
    evaluation q n w z = (count n:ℂ)⁻¹ * Cut.chart q n w z := by
  rw [evaluation,LinearMap.smul_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv]

theorem evaluated_scale (w : Space (q+1)) (z : Config n) (a : ℂ) :
    evaluation q n (a • w) z = a * evaluation q n w z := by
  rw [evaluated,evaluated,Cut.chart_scale,mul_left_comm]

include M D in
theorem metric (hw : w ∈ sector _ n) :
    ‖w‖^2 = ∫ z, ‖evaluation _ n w z‖^2 ∂configMeasure μ n := by
  have hh : (∫ z, ‖Cut.chart _ n w z‖^2 ∂configMeasure μ n) =
      (n.factorial:ℝ)*‖w‖^2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((value_continuous w n).norm.pow 2).aestronglyMeasurable,norm_lintegral M D hw,
      ENNReal.toReal_ofReal (by positivity)]
  have hp := count_pos n
  simp only [evaluation,LinearMap.smul_apply,Pi.smul_apply,norm_smul,mul_pow,
    norm_inv,Real.norm_of_nonneg hp.le,inv_pow,integral_const_mul,hh,← count_square]
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

end Laughlin.Occupied.Polar
