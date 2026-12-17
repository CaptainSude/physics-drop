import Laughlin.CapArea

/-! # Quadratic area growth in the normalized disc -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Stereo
theorem contracts (B : Axes μ d R) (a : X) (z w : ℂ) :
    d (place B a 1 1 z) (place B a 1 1 w) ≤ separation z w := by
  have H (u) : 1 ≤ normFactor u := by
    nlinarith only [power u,positive u,sq_nonneg ‖u‖]
  simp only [place,Complex.ofReal_one,one_mul,dist B a]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (H z) (H w))

theorem area_lower (h : ‖w‖ < 1) : 1 ≤ 4 * areaFactor 1 ‖w‖ := by
  have h₁ : metricFactor 1 ‖w‖ ≤ 2 := by
    simp only [metricFactor,one_pow,one_mul]
    nlinarith only [h,norm_nonneg w]
  have h₂ := pow_le_pow_left₀ (metric_pos 1 ‖w‖).le h₁ 2
  rw [areaFactor,← mul_div_assoc,le_div_iff₀ (pow_pos (metric_pos _ _) _)]
  linarith only [h₂]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : Regular B)

theorem separation_meas : Measurable (Function.uncurry separation) :=
  (measurable_fst.sub measurable_snd).norm

include D
theorem dominates (a : X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (place B a 1 1 z) ∂disk R) ≤ 4 * ∫⁻ x, f x ∂μ := by
  have H := area D hf a zero_lt_one (norm_one (α := ℂ)) true
  refine le_trans ?_ (mul_le_mul_left' (lintegral_mono
    (show {x | compareRadius true (d a x) (√((1:ℝ)^2/(1+1^2)))}.indicator f ≤ f from
      indicator_le_self' (fun _ _ ↦ bot_le))) (4:ℝ≥0∞))
  rw [H,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono_ae
  filter_upwards [in_disk R] with w hw
  have h : 1 ≤ 4 * ENNReal.ofReal (areaFactor 1 ‖w‖) := by
    have hh := ENNReal.ofReal_le_ofReal (area_lower hw)
    rw [ENNReal.ofReal_mul (by norm_num)] at hh
    norm_num at hh
    exact hh
  rw [← mul_assoc]
  exact le_mul_of_one_le_left' h

theorem geometry : Geometry (disk R) separation 4 := by
  refine ⟨separation_meas,fun z ↦ ⟨(measurable_const.sub measurable_id).norm,
    fun _ ↦ norm_nonneg _,by simp,fun r hr ↦ ?_⟩,norm_sub_rev, norm_sub_le_norm_sub_add_norm_sub⟩
  obtain ⟨a,-⟩ := (show ∀ᵐ _ : X ∂μ, True from Eventually.of_forall (fun _ ↦ trivial)).exists
  let S := {x | d (place B a 1 1 z) x ≤ r}
  have hm : MeasurableSet S := measurableSet_le (B.area.area _).meas measurable_const
  have ha := (B.area.area (place B a 1 1 z)).ball r hr
  rw [one_mul] at ha
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_measureReal,ENNReal.ofReal_mul (by norm_num)]
  norm_num
  refine le_trans ?_ (mul_le_mul_left' (ENNReal.ofReal_le_ofReal ha) (4:ℝ≥0∞))
  change _ ≤ 4 * ENNReal.ofReal (μ.real S)
  rw [ofReal_measureReal,← lintegral_indicator_one hm]
  refine le_trans ?_ (dominates D a (measurable_one.indicator hm))
  rw [← lintegral_indicator_one (measurableSet_le
    (show Measurable (separation z) from (measurable_const.sub measurable_id).norm) measurable_const)]
  apply lintegral_mono
  intro w
  dsimp only
  by_cases h : separation z w ≤ r
  · rw [indicator_of_mem (show w ∈ {w | separation z w ≤ r} from h),
      indicator_of_mem (show place B a 1 1 w ∈ S from (contracts B a _ _).trans h)]
    exact le_rfl
  · rw [indicator_of_notMem (show w ∉ {w | separation z w ≤ r} from h)]
    exact bot_le

end Stereo
end Laughlin.Sphere
