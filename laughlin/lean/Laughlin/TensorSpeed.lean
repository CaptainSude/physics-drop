import Laughlin.SpinTensor

/-! # Differentiation and the squared Hilbert lengths of the two derivatives -/
noncomputable section
namespace Laughlin.Spin
open Chart Finset Braid Real

def multiplier (z : ℂ) (ω : ℝ) {q : ℕ} (σ : Bits q) : ℂ :=
  ((freq (prob z) σ * ω:ℝ):ℂ)*Complex.I
def tangent (q : ℕ) (z : ℂ) (ω t : ℝ) (σ : Bits q) :=
  centered q z ω t σ * multiplier z ω σ
def second (q : ℕ) (z : ℂ) (ω t : ℝ) (σ : Bits q) :=
  tangent q z ω t σ * multiplier z ω σ

variable (q : ℕ) (z : ℂ) (ω t : ℝ)

theorem centered_deriv : HasDerivAt (centered q z ω) (tangent q z ω t) t := by
  apply hasDerivAt_pi.mpr
  intro σ
  have h := (Sphere.phase_path (freq (prob z) σ * ω) t).const_mul (tensor q z σ)
  rw [← mul_assoc] at h
  exact h

theorem second_deriv : HasDerivAt (tangent q z ω) (second q z ω t) t := by
  apply hasDerivAt_pi.mpr
  intro σ
  exact (hasDerivAt_pi.mp (centered_deriv q z ω t) σ).mul_const _

def lengthSq (f : Bits q → ℂ) := ∑ σ, ‖f σ‖^2

theorem unit : lengthSq q (centered q z ω t) = 1 := by
  simpa only [lengthSq,expectation,tensor_mass,mul_one] using mass_one (prob z) q

theorem multiplier_norm (σ : Bits q) :
    ‖multiplier z ω σ‖^2 = freq (prob z) σ ^ 2 * ω ^ 2 := by
  rw [multiplier,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_pow]

theorem first_length : lengthSq q (tangent q z ω t) ≤ q*ω^2 := by
  have h := mul_le_mul_of_nonneg_right (variance_le (prob_nn z) (prob_le z) q) (sq_nonneg ω)
  simp only [lengthSq,tangent,norm_mul,mul_pow,tensor_mass,multiplier_norm,
    ← mul_assoc,← sum_mul]
  exact h

theorem second_length : lengthSq q (second q z ω t) ≤ 3*(q:ℝ)^2*ω^4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (fourth_le (prob_nn z) (prob_le z) q) (show 0 ≤ ω^4 by positivity))
  rw [lengthSq,expectation,sum_mul]
  apply sum_le_sum
  intro σ _
  simp only [second,tangent,norm_mul,mul_pow,tensor_mass,multiplier_norm]
  exact le_of_eq (by ring)

end Laughlin.Spin
