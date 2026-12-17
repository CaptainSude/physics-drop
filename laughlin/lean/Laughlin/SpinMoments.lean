import Laughlin.Bits

/-! # Speed and acceleration moments -/
noncomputable section
namespace Laughlin.Spin
open Finset Real

variable {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (q : ℕ)
include h₀ h₁

theorem variance_le : expectation p q (fun x ↦ x^2) ≤ q := by
  rw [variance]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (mul_le_one₀ h₁ (sub_nonneg.mpr h₁) (sub_le_self _ h₀))

theorem fourth_le : expectation p q (fun x ↦ x^4) ≤ 3*(q:ℝ)^2 := by
  have ht := sub_nonneg.mpr h₁
  have hs := sub_le_self (1:ℝ) h₀
  have hc : p*(1-p)^4+(1-p)*p^4 ≤ 1 :=
    (add_le_add (mul_le_of_le_one_right h₀ (pow_le_one₀ ht hs))
      (mul_le_of_le_one_right ht (pow_le_one₀ h₀ h₁))).trans (by linarith only)
  induction q with
  | zero => rw [expectation_zero]; norm_num
  | succ q h =>
    have he := mul_le_one₀ h₁ ht hs
    have hv : 6*p*(1-p) * expectation p q (fun x ↦ x^2) ≤ 6*(q:ℝ) :=
      mul_le_mul (by linarith only [he]) (variance_le h₀ h₁ q)
        (by rw [variance]; positivity) (by norm_num)
    rw [fourth_step]
    push_cast
    linarith only [hv,h,hc]

end Laughlin.Spin
