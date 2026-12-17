import Laughlin.DilationMetric

/-! # Product change of variables on the sphere -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Dilation
variable {t : ℝ}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : Regular B)

def weight (d : X → X → ℝ) (a : X) (t : ℝ) (x : X) := jacobian t (t-1) (square d a x)
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem meas_weight (B : Axes μ d R) (a : X) (t : ℝ) :
    Measurable (weight d a t) := by
  have h : Measurable (square d a) := (B.area.area a).meas.pow_const 2
  unfold weight jacobian
  exact measurable_const.div ((measurable_const.add (measurable_const.mul h)).pow_const 2)

include D

theorem change (a : X) (ht : 0 < t) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (weight d a t x) * f (move B a t x) ∂μ := by
  have hg : Measurable (fun x ↦ ENNReal.ofReal (weight d a t x) * f (move B a t x)) :=
    (meas_weight B a t).ennreal_ofReal.mul (hf.comp (meas D a t))
  rw [D.integrate hf a,D.integrate hg a]
  have he := Fraction.integral ht (b := t-1) (by linarith)
    (f := fun u ↦ ∫⁻ v, f (atRadius B a u (R.p v)) ∂ν)
  rw [endpt ht] at he
  refine he.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [weight,square,(Regular.parameters B a hu (R.unit v)).1,sq_sqrt hu.1.le,
    action B a t hu (R.unit v)]

theorem product (a : X) (ht : 0 < t) {n : ℕ} {f : (Fin n → X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂configMeasure μ n) =
    ∫⁻ x, (∏ i, ENNReal.ofReal (weight d a t (x i))) * f (move B a t ∘ x)
      ∂configMeasure μ n := by
  have he := tensor_map (μ := μ) (ν := μ) MeasurableSet.univ
    (meas_weight B a t).ennreal_ofReal (meas D a t) (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun f hf ↦ by simpa only [indicator_univ] using change D a ht hf) hf
  simpa using he

end Dilation
end Laughlin.Sphere
