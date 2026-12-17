import Laughlin.SwapChart

/-! # Cost of conditioning on the second copy -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

theorem mean_difference (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, |f x-g x| ≤ a) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ a := by
  rw [← integral_sub hf hg]
  exact expectation μ h

theorem Test.pair (hf : Test L a f) (hg : Test R b g) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Integrable (fun x ↦ f x*g x) μ :=
  Integrable.of_bound (hf.meas.mul hg.meas).aestronglyMeasurable (a*b)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hf.bound x) (hg.bound x) (abs_nonneg _) hf.nn)

namespace Window
variable (W : Window μ ν L R ε)

include W
theorem product (h : Test (twice L) a F) (k : Test (twice R) b G) :
    |(∫ z, F z*G z ∂μ.prod ν) -
      (∫ z, F z ∂μ.prod ν)*(∫ z, G z ∂μ.prod ν)| ≤ 2*ε*a*b := by
  have hf := h.mean W.inside ν
  have hg := k.mean W.outside ν
  have he := h.pair k (μ.prod ν)
  have hh := mean_difference he.integral_prod_left (hf.pair hg μ)
    (fun x ↦ W.second (h.slice W.inside x) (k.slice W.outside x))
  rw [integral_prod _ he,integral_prod _ (h.integrable _),integral_prod _ (k.integrable _)]
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (W.first hf hg)).trans_eq (by ring))

theorem odd (h : Test (twice L) a F) (odd : ∀ z, F z.swap = -F z) :
    |∫ z, F z ∂μ.prod ν| ≤ ε*a := by
  have h₀ : (∫ z, F z ∂μ.prod μ) = 0 := by
    have he := integral_prod_swap (μ := μ) (ν := μ) F
    simp only [odd,integral_neg] at he
    linarith
  have h₁ := mean_difference (h.mean W.inside μ |>.integrable μ)
    (h.mean W.inside ν |>.integrable μ) (fun x ↦ W.matchMean (h.slice W.inside x))
  rw [← integral_prod _ (h.integrable _),← integral_prod _ (h.integrable _),
    h₀,zero_sub,abs_neg] at h₁
  exact h₁

theorem split (h : Test (twice L) a F) (odd : ∀ z, F z.swap = -F z)
    (k : Test (twice R) b G) : |∫ z, F z*G z ∂μ.prod ν| ≤ 3*ε*a*b := by
  have hh := W.product h k
  have hu := mul_le_mul (W.odd h odd) (expectation (μ.prod ν) k.bound)
    (abs_nonneg _) ((abs_nonneg _).trans (W.odd h odd))
  rw [← abs_mul] at hu
  have he := abs_sub_le (∫ z, F z*G z ∂μ.prod ν) ((∫ z, F z ∂μ.prod ν)*(∫ z, G z ∂μ.prod ν)) 0
  simp only [sub_zero] at he
  exact he.trans ((add_le_add hh hu).trans_eq (by ring))

end Window
end Laughlin.Swap

