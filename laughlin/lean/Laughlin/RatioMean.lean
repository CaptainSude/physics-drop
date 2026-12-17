import Laughlin.PhaseAverage

/-! # The average of a ratio of two linear spinor factors -/
noncomputable section
namespace Laughlin.Sphere.Angle
open MeasureTheory Complex
variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  (R : Angle ν) {a b : ℂ}

theorem coef (h : ‖b‖ < ‖a‖) : (∫ t, R.piece a b 0 t ∂ν) = 1/a := by
  have hc := R.recurrence h 0
  rw [R.zero h 1 (by decide)] at hc
  simp at hc
  exact (eq_div_iff (norm_pos_iff.mp ((norm_nonneg b).trans_lt h))).mpr
    ((mul_comm _ _).trans hc)

theorem ratio (h : ‖b‖ < ‖a‖) (c e : ℂ) :
    Integrable (fun t ↦ (c+e*R.p t)/(a+b*R.p t)) ν ∧
    (∫ t, (c+e*R.p t)/(a+b*R.p t) ∂ν) = c/a := by
  have h₁ := (R.integrable h 0).const_mul c
  have h₂ := (R.integrable h 1).const_mul e
  have he (t : Θ) : (c+e*R.p t)/(a+b*R.p t) =
      c * R.piece a b 0 t + e * R.piece a b 1 t := by
    rw [piece,piece,pow_zero,pow_one,add_div,mul_one_div,mul_div_assoc]
  simp_rw [he]
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    R.coef h,R.zero h 1 (by decide),mul_zero,add_zero,mul_one_div]

theorem real_ratio (h : ‖b‖ < ‖a‖) (c e : ℂ) :
    Integrable (fun t ↦ ((c+e*R.p t)/(a+b*R.p t)).re) ν ∧
    (∫ t, ((c+e*R.p t)/(a+b*R.p t)).re ∂ν) = (c/a).re := by
  obtain ⟨hi,he⟩ := R.ratio h c e
  exact ⟨Complex.reCLM.integrable_comp hi,
    (reCLM.integral_comp_comm hi).trans (congrArg Complex.re he)⟩

theorem inverse_linear (e : ℂ) :
    (∫ t, (e*(R.p t)⁻¹).re ∂ν) = 0 := by
  have he := (R.reverse.real_ratio (a := 1) (b := 0) (by simp) 0 e).2
  simpa [reverse] using he

end Laughlin.Sphere.Angle
