import Laughlin.UnitDisc

/-! # Area of stereographic images, with the boundary treated exactly -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Stereo
variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (D : Regular B) (hf : Measurable f)
include D hf

theorem cutoff (a : X) (hz : ‖z‖ = 1) (hs : s ∈ Ioo (0:ℝ) 1) (b : Bool) :
    (∫⁻ x, {x | compareRadius b (d a x) (√s)}.indicator f x ∂μ) =
      ∫⁻ u in Ioo (0:ℝ) s, ∫⁻ t, f (atRadius B a u (z*R.p t)) ∂ν := by
  have hS : MeasurableSet {x | compareRadius b (d a x) (√s)} := by
    cases b
    · exact measurableSet_le (B.area.area a).meas measurable_const
    · exact measurableSet_lt (B.area.area a).meas measurable_const
  have hs' : Ioo (0:ℝ) s ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right hs.2.le
  have hne : ∀ᵐ u : ℝ, u ≠ s := by
    apply ae_iff.mpr
    simp
  rw [D.phase (hf.indicator hS) a hz]
  have hsub : volume.restrict (Ioo (0:ℝ) s) =
      (volume.restrict (Ioo (0:ℝ) 1)).restrict (Ioo (0:ℝ) s) := by
    rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hs']
  rw [hsub,← lintegral_indicator (s := Ioo (0:ℝ) s) measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hne] with u hu hn
  have h (t) : atRadius B a u (z*R.p t) ∈ {x | compareRadius b (d a x) (√s)} ↔ u < s := by
    rw [mem_setOf,(Regular.parameters B a hu (show ‖z*R.p t‖ = 1 by rw [norm_mul,hz,R.unit,one_mul])).1]
    cases b
    · exact (sqrt_le_sqrt_iff hs.1.le).trans ⟨fun h ↦ h.lt_of_ne hn,le_of_lt⟩
    · exact sqrt_lt_sqrt_iff hu.1.le
  by_cases hu' : u < s
  · rw [indicator_of_mem (show u ∈ Ioo (0:ℝ) s from ⟨hu.1,hu'⟩)]
    exact lintegral_congr fun t ↦ indicator_of_mem ((h t).mpr hu') f
  · rw [indicator_of_notMem (show u ∉ Ioo (0:ℝ) s from fun H ↦ hu' H.2)]
    simp_rw [fun t ↦ indicator_of_notMem (mt (h t).mp hu') f,lintegral_zero]

omit D hf [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem fraction_place (B : Axes μ d R) (a : X) (hr : 0 < r) (hz : ‖z‖ = 1)
    (hs : 0 < s) (t : Θ) :
    place B a r z (draw R (s,t)) = atRadius B a (fraction (r^2) (r^2) s) (z*R.p t) := by
  rw [place,draw,show (r:ℂ)*z*(↑(√s)*R.p t) = (↑(r*√s):ℂ)*(z*R.p t) by push_cast; ring,
    project_radius B a (mul_pos hr (sqrt_pos.mpr hs))
      (show ‖z*R.p t‖ = 1 by rw [norm_mul,hz,R.unit,one_mul]),mul_pow,sq_sqrt hs.le,fraction]

theorem area (a : X) (hr : 0 < r) (hz : ‖z‖ = 1) (b : Bool) :
    (∫⁻ x, {x | compareRadius b (d a x) (√(r^2/(1+r^2)))}.indicator f x ∂μ) =
    ∫⁻ w, ENNReal.ofReal (areaFactor r ‖w‖) * f (place B a r z w) ∂disk R := by
  have hs : r^2/(1+r^2) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  rw [cutoff D hf a hz hs b,Fraction.integral (by positivity) (by positivity)]
  refine Eq.trans ?_ (disk_formula R (Measurable.mul
    (measurable_area (measurable_const (a := r)) measurable_id.norm).ennreal_ofReal
    (hf.comp (place_meas D a r z)))).symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  simp only [id_eq,draw_norm,areaFactor,metricFactor,sq_sqrt hu.1.le,
    Function.comp_apply,fraction_place B a hr hz hu.1,jacobian]

end Stereo
end Laughlin.Sphere
