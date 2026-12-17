import Laughlin.PolarArea

/-!
# A radial Jacobian used for both stereographic charts and dilations

The radial parameter is always the square of a radius. For a cap use
b=t. For a conformal map of the full sphere use b=t−1.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Set
open scoped ENNReal

def fraction (t b s : ℝ) := t*s / (1+b*s)
def jacobian (t b s : ℝ) := t / (1+b*s)^2

namespace Fraction
variable {t b s : ℝ} (ht : 0 < t) (hb : 0 < 1+b) (hs : s ∈ Ioo (0:ℝ) 1)

include hb
theorem denominator (hs : s ∈ Ioo (0:ℝ) 1) : 0 < 1+b*s := by
  linarith only [hs.2,mul_pos hb hs.1]

include ht

theorem interior (hs : s ∈ Ioo (0:ℝ) 1) :
    fraction t b s ∈ Ioo (0:ℝ) (t/(1+b)) := by
  have hd := denominator hb hs
  exact ⟨div_pos (mul_pos ht hs.1) hd,(div_lt_div_iff₀ hd hb).mpr
    (by linarith only [mul_lt_mul_of_pos_left hs.2 ht])⟩

theorem image : fraction t b '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) (t/(1+b)) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ h ↦ interior ht hb h)) ?_
  intro v hv
  have h := (lt_div_iff₀ hb).mp hv.2
  have hd : 0 < t-b*v := by linarith only [h,hv.1]
  refine ⟨v/(t-b*v),⟨div_pos hv.1 hd,(div_lt_one hd).mpr (by linarith only [h])⟩,?_⟩
  rw [fraction,div_eq_iff (by
    apply (denominator hb _).ne'
    exact ⟨div_pos hv.1 hd,(div_lt_one hd).mpr (by linarith only [h])⟩)]
  linear_combination div_mul_cancel₀ v hd.ne'

theorem inj : InjOn (fraction t b) (Ioo (0:ℝ) 1) := by
  intro s hs u hu e
  have h := (div_eq_div_iff (denominator hb hs).ne' (denominator hb hu).ne').mp e
  exact mul_left_cancel₀ ht.ne' (by linarith only [h] : t*s = t*u)

omit ht in
theorem derivative (t : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fraction t b) (jacobian t b s) s := by
  have hd := (hasDerivAt_id' s)
  have h := (hd.const_mul t).fun_div ((hd.const_mul b).const_add 1) (denominator hb hs).ne'
  apply h.congr_deriv
  unfold jacobian
  ring

theorem integral {f : ℝ → ℝ≥0∞} :
    (∫⁻ u in Ioo (0:ℝ) (t/(1+b)), f u) =
      ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (jacobian t b s) * f (fraction t b s) := by
  rw [← image ht hb,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun _ hs ↦ (derivative hb t hs).hasDerivWithinAt) (inj ht hb)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [jacobian,abs_of_pos (div_pos ht (pow_pos (denominator hb hu) 2))]

end Fraction
end Laughlin.Sphere
