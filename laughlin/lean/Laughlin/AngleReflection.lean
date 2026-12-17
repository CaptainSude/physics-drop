import Laughlin.SphereCongruence

/-!
# Uniform angular averages

Invariance under complex conjugation follows from rotational invariance
by averaging the quotient of two independent angles in both orders.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

namespace Angle
variable (R : Angle ν) {f : ℂ → ℝ≥0∞} (hf : Measurable f)

include hf
theorem translate (hz : ‖z‖ = 1) :
    (∫⁻ t, f (z*R.p t) ∂ν) = ∫⁻ t, f (R.p t) ∂ν := by
  obtain ⟨e,he,h⟩ := R.spin z hz
  exact (lintegral_congr (fun t ↦ congrArg f (h t).symm)).trans
    (he.lintegral_comp (hf.comp R.meas))

variable [IsProbabilityMeasure ν]

theorem reflect :
    (∫⁻ t, f (conj (R.p t)) ∂ν) = ∫⁻ t, f (R.p t) ∂ν := by
  let F (t u : Θ) := f (conj (R.p t)*R.p u)
  have hm : Measurable (Function.uncurry F) := hf.comp
    ((Complex.continuous_conj.measurable.comp (R.meas.comp measurable_fst)).mul
      (R.meas.comp measurable_snd))
  have h₁ (t : Θ) : (∫⁻ u, F t u ∂ν) = ∫⁻ u, f (R.p u) ∂ν :=
    R.translate hf (by rw [Complex.norm_conj,R.unit])
  have h₂ (u : Θ) : (∫⁻ t, F t u ∂ν) = ∫⁻ t, f (conj (R.p t)) ∂ν := by
    have h := R.translate (f := fun w ↦ f (conj w))
      (hf.comp Complex.continuous_conj.measurable) (z := conj (R.p u))
      (by rw [Complex.norm_conj,R.unit])
    simp only [map_mul,starRingEnd_self_apply] at h
    simpa [F,mul_comm] using h
  have he := lintegral_lintegral_swap (μ := ν) (ν := ν) hm.aemeasurable
  simp only [h₁,h₂,lintegral_const,measure_univ,mul_one] at he
  exact he.symm

end Angle
end Laughlin.Sphere
