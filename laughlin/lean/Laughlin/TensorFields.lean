import Laughlin.TensorSpeed

/-!
# Occupation of a symmetric-power orbital

The two real-linear maps are creation and annihilation after orthogonal
projection onto the symmetric tensor power. The only operator inequality
specified here is the fermion contraction inequality.
-/
noncomputable section
namespace Laughlin.Spin
open Transport Real Braid

variable {q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Fields (q : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Bits q → ℂ) →L[ℝ] Op E

def contraction (T : Fields q E) := ∀ x, ‖T x‖^2 ≤ lengthSq q x

structure TensorFields (q : ℕ) (O : ℂ → Op E) where
  b : Fields q E
  c : Fields q E
  up : contraction b
  down : contraction c
  occupation : ∀ z (p : ℂ), ‖p‖ = 1 → O z =
    b (fun σ ↦ p*tensor q z σ) * c (fun σ ↦ p*tensor q z σ)

namespace contraction
variable {T : Fields q E} (h : contraction T) (z : ℂ) {ω : ℝ} (t : ℝ)
include h

theorem value (ω) : ‖T (centered q z ω t)‖ ≤ 1 := by
  have ht := (h _).trans (unit q z ω t).le
  nlinarith only [ht]

theorem first (hω : |ω| ≤ 8) : ‖T (tangent q z ω t)‖ ≤ 8*√q := by
  have ht := (h _).trans (first_length q z ω t)
  have hw := pow_le_pow_left₀ (abs_nonneg _) hω 2
  rw [sq_abs] at hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))

theorem accel (hω : |ω| ≤ 8) : ‖T (second q z ω t)‖ ≤ 128*q := by
  have ht := (h _).trans (second_length q z ω t)
  have hw : ω^4 ≤ 8^4 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hω 4
    simpa only [Even.pow_abs (by decide : Even 4)] using he
  apply le_of_sq_le_sq _ (by positivity)
  exact ht.trans ((mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 3*(q:ℝ)^2 by positivity)).trans (by nlinarith only [sq_nonneg (q:ℝ)]))

end contraction

theorem field_deriv (T : Fields q E) (z : ℂ) (ω t : ℝ) :
    HasDerivAt (fun u ↦ T (centered q z ω u)) (T (tangent q z ω t)) t :=
  T.hasFDerivAt.comp_hasDerivAt t (centered_deriv q z ω t)

theorem field_second (T : Fields q E) (z : ℂ) (ω t : ℝ) :
    HasDerivAt (fun u ↦ T (tangent q z ω u)) (T (second q z ω t)) t :=
  T.hasFDerivAt.comp_hasDerivAt t (second_deriv q z ω t)

end Laughlin.Spin
