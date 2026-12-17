import Laughlin.Spread
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two bare spherical integrals

The mean logarithm is independent of the pole. The integral of ℓ/d over
a ball of radius ℓ is exactly 2ℓ² for probability area. These identities
are used against the density of a separated reference configuration.
-/
noncomputable section
open MeasureTheory Real Set Filter
namespace Laughlin.Tracer.Plasma
open Six

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {ℓ : ℝ}

def invCap (d : X → X → ℝ) (a : X) (ℓ : ℝ) (x : X) :=
  ℓ * (Ioo 0 (ℓ^2)).indicator (fun t : ℝ ↦ t^(-(1/2:ℝ))) (square d a x)

variable (G : SphereArea μ d)
include G

omit [IsProbabilityMeasure μ] in
theorem invCap_inside {x a : X} (h : 0 < d a x) (h' : d a x < ℓ) :
    invCap d a ℓ x = ℓ / d a x := by
  have hmem : square d a x ∈ Ioo 0 (ℓ^2) :=
    ⟨pow_pos h _, pow_lt_pow_left₀ h' h.le (by decide)⟩
  rw [invCap, indicator_of_mem hmem, square, Real.rpow_neg (sq_nonneg _),
    ← sqrt_eq_rpow, sqrt_sq ((G.area _).nn _),div_eq_mul_inv]

omit G [MeasurableSpace X] [IsProbabilityMeasure μ] in
theorem invCap_nn (a : X) (hl : 0 < ℓ) (x : X) : 0 ≤ invCap d a ℓ x :=
  mul_nonneg hl.le (indicator_nonneg (fun _ ht ↦ Real.rpow_nonneg ht.1.le _) _)

theorem inv_int (a : X) : Integrable (fun x ↦ (d a x)⁻¹) μ := by
  have h := (G.toGeometry.row_inner (by decide : 3 < 6)).integrable a
  apply h.congr
  filter_upwards [(G.area a).ae_pos] with x hx
  rw [singular_rpow _ hx]; norm_num [exponent, Real.rpow_neg hx.le]

theorem invCap_int (a : X) (ℓ : ℝ) : Integrable (invCap d a ℓ) μ := by
  let E := square d a ⁻¹' Ioo 0 (ℓ^2)
  have hm : MeasurableSet E := measurableSet_Ioo.preimage ((G.area a).meas.pow_const 2)
  apply (((inv_int G a).const_mul ℓ).indicator hm).congr
  refine Eventually.of_forall fun x ↦ ?_
  by_cases he : x ∈ E
  · have hh : square d a x ∈ Ioo 0 (ℓ^2) := he
    rw [indicator_of_mem he, invCap,indicator_of_mem hh, square,
      Real.rpow_neg (sq_nonneg _),← sqrt_eq_rpow, sqrt_sq ((G.area _).nn _)]
  · have hh : square d a x ∉ Ioo 0 (ℓ^2) := he
    rw [indicator_of_notMem he,invCap,indicator_of_notMem hh,mul_zero]

theorem invCap_integral (a : X) (hl : 0 < ℓ) (hl' : ℓ ≤ 1) :
    (∫ x, invCap d a ℓ x ∂μ) = 2 * ℓ^2 := by
  have hm : Measurable (square d a) := (G.area a).meas.pow_const 2
  have h : Measurable ((Ioo 0 (ℓ^2)).indicator (fun t : ℝ ↦ t^(-(1/2:ℝ)))) :=
    (measurable_id.pow_const _).indicator measurableSet_Ioo
  have he : Ioo 0 (ℓ^2) ⊆ Ioo (0:ℝ) 1 :=
    Ioo_subset_Ioo le_rfl (pow_le_one₀ hl.le hl')
  unfold invCap
  rw [integral_const_mul,← integral_map hm.aemeasurable h.aestronglyMeasurable,
    uniform_square G a, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,inter_eq_self_of_subset_left he,
    setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (sq_nonneg _),
    integral_rpow (Or.inl (by norm_num)), show -(1/2:ℝ)+1 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, sqrt_sq hl.le, sqrt_zero]
  ring

theorem log_int (a : X) : Integrable (fun x ↦ log (d a x)) μ := by
  refine (inv_int G a).mono' (G.area a).meas.log.aestronglyMeasurable ?_
  filter_upwards [(G.area a).ae_pos] with x hx
  rw [Real.norm_eq_abs,abs_of_nonpos (log_nonpos hx.le (G.unit _ _)),← log_inv]
  exact (log_le_sub_one_of_pos (inv_pos.mpr hx)).trans (by linarith)

theorem log_mean (a : X) :
    (∫ x, log (d a x) ∂μ) = ∫ t in Ioo (0:ℝ) 1, log (√t) := by
  have h : Measurable (fun t : ℝ ↦ log (√t)) := measurable_id.sqrt.log
  have hm : Measurable (square d a) := (G.area a).meas.pow_const 2
  rw [← uniform_square G a,integral_map hm.aemeasurable h.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [square,sqrt_sq ((G.area _).nn _)])

end Laughlin.Tracer.Plasma

