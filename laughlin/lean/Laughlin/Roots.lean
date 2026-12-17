import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A finite mean-value inequality

A rotation of a single pin inserts one linear spinor factor per electron.
Averaging at only N+1 phases recovers the constant coefficient exactly.
This avoids a continuous angular integral through possible coincidences.
-/
noncomputable section
open Finset Complex
namespace Laughlin.Tracer

variable {N k : ℕ}

def root (N : ℕ) := Complex.exp ((2 * Real.pi * I) / ((N:ℂ)+1))

theorem root_norm (N : ℕ) : ‖root N‖ = 1 := by
  rw [root, Complex.norm_exp]
  have h : ((N:ℂ)+1) = ((N+1:ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  rw [Complex.div_ofReal_re]; simp

theorem root_power (N : ℕ) : root N ^ (N+1) = 1 := by
  have h : (N:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  rw [root, ← Complex.exp_nat_mul, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ h, Complex.exp_two_pi_mul_I]

theorem root_period (hk : 0 < k) (hk' : k ≤ N) : root N ^ k ≠ 1 := by
  rw [root, ← Complex.exp_nat_mul]
  intro h
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  have hπ : 2 * (Real.pi:ℂ) * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hN : (N:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have he : (k:ℂ) = z * ((N:ℂ)+1) := by
    apply mul_right_cancel₀ hπ
    rw [← mul_div_assoc, div_eq_iff hN] at hz
    rw [hz]; ring
  have hZ : (k:ℤ) = z * ((N:ℤ)+1) := by exact_mod_cast he
  by_cases hzp : 1 ≤ z
  · nlinarith
  · nlinarith

theorem root_sum (hk : 0 < k) (hk' : k ≤ N) :
    ∑ i ∈ range (N+1), (root N ^ i)^k = 0 := by
  simp_rw [← pow_mul, Nat.mul_comm _ k, pow_mul]
  rw [geom_sum_eq (root_period hk hk'), ← pow_mul, Nat.mul_comm, pow_mul, root_power,
    one_pow, sub_self, zero_div]

def affine (u v : Fin N → ℂ) (z : ℂ) := ∏ i, (z * v i + u i)

theorem affine_mean (u v : Fin N → ℂ) :
    (∑ k ∈ range (N+1), affine u v (root N ^ k)) = (N+1:ℂ) * ∏ i, u i := by
  unfold affine
  simp_rw [prod_add, prod_mul_distrib, prod_const]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single_of_mem ∅ (by simp)]
  · simp
  · intro t _ ht
    have h : #t ≤ N := by simpa using card_le_univ t
    rw [root_sum (card_pos.mpr (nonempty_iff_ne_empty.mpr ht)) h, zero_mul, zero_mul]

theorem affine_square (u v : Fin N → ℂ) :
    ((N:ℝ)+1) * ‖∏ i, u i‖^2 ≤ ∑ k ∈ range (N+1), ‖affine u v (root N ^ k)‖^2 := by
  have h := norm_sum_le (range (N+1)) (fun k ↦ affine u v (root N ^ k))
  rw [affine_mean, norm_mul, show (N:ℂ)+1 = ((N+1:ℝ) : ℂ) by push_cast; rfl,
    norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have h' := sum_mul_sq_le_sq_mul_sq (range (N+1)) (fun _ ↦ (1:ℝ))
    (fun k ↦ ‖affine u v (root N ^ k)‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at h'
  have h₀ := (pow_le_pow_left₀ (by positivity) h 2).trans h'
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N+1)
  rw [mul_pow] at h₀
  rw [← mul_assoc, ← sq]
  exact h₀

end Laughlin.Tracer

