import Laughlin.ProbeScale

/-! # Normalized affine spinors and their first derivatives -/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Complex Sphere
open scoped ComplexConjugate Real

def liftRadius (z : ℂ) := √(metric z)
def first (z : ℂ) := (liftRadius z)⁻¹
def slope (z v : ℂ) := -((conj z*v).re / liftRadius z) / liftRadius z^2

theorem liftRadius_sq (z : ℂ) : liftRadius z^2 = metric z :=
  Real.sq_sqrt (metric_pos z).le

theorem liftRadius_one (z : ℂ) : 1 ≤ liftRadius z := by
  rw [liftRadius,Real.le_sqrt zero_le_one (metric_pos z).le,one_pow,metric]
  exact le_add_of_nonneg_right (normSq_nonneg _)

theorem liftRadius_pos (z) : 0 < liftRadius z := zero_lt_one.trans_le (liftRadius_one z)

theorem liftRadius_norm (z : ℂ) : ‖z‖ ≤ liftRadius z := by
  rw [liftRadius,Real.le_sqrt (norm_nonneg _) (metric_pos z).le,Complex.sq_norm,metric]
  exact le_add_of_nonneg_left zero_le_one

theorem first_derivative {z : ℝ → ℂ} {v : ℂ} {t : ℝ} (hz : HasDerivAt z v t) :
    HasDerivAt (fun t ↦ first (z t)) (slope (z t) v) t := by
  have hh : HasDerivAt (fun u ↦ metric (z u)) (2*(conj (z t)*v).re) t :=
    (normSq_deriv hz).const_add 1
  have hd := (hh.sqrt (metric_pos _).ne').inv (liftRadius_pos _).ne'
  apply hd.congr_deriv
  unfold slope liftRadius
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem slope_bound (z v : ℂ) : |slope z v| * liftRadius z ≤ ‖v‖ := by
  have hp := liftRadius_pos z
  have he : |(conj z*v).re| ≤ liftRadius z * ‖v‖ := by
    apply (abs_re_le_norm _).trans
    rw [norm_mul,norm_conj]
    exact mul_le_mul_of_nonneg_right (liftRadius_norm z) (norm_nonneg _)
  rw [slope,abs_div,abs_neg,abs_div,abs_of_pos hp,abs_of_pos (pow_pos hp _)]
  field_simp
  apply he.trans
  nlinarith only [mul_le_mul_of_nonneg_right (liftRadius_one z) (mul_nonneg hp.le (norm_nonneg v))]

theorem coordinate_speed (z v : ℂ) :
    ‖(slope z v:ℂ)‖ + ‖v*(first z:ℂ)+z*(slope z v:ℂ)‖ ≤ 3*‖v‖ := by
  have hs := slope_bound z v
  have hl := (le_mul_of_one_le_right (abs_nonneg _) (liftRadius_one z)).trans hs
  have hf : ‖(first z:ℂ)‖ ≤ 1 := by
    rw [first,Complex.norm_of_nonneg (inv_nonneg.mpr (liftRadius_pos _).le)]
    exact inv_le_one_of_one_le₀ (liftRadius_one z)
  apply (add_le_add le_rfl (norm_add_le _ _)).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := (mul_le_mul_of_nonneg_right (liftRadius_norm z) (abs_nonneg (slope z v)))
  rw [mul_comm (liftRadius z)] at hh
  linarith only [hl,hh,hs,mul_le_of_le_one_right (norm_nonneg v) hf]

end Laughlin.Chart
