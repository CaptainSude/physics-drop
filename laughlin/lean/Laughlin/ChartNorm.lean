import Laughlin.Monomial
import Mathlib.Tactic.LinearCombination

/-! # The spherical polynomial norm and its high modes -/

noncomputable section
open Finset Polynomial Real
namespace Laughlin.Jets

def size (q : ℕ) (S : ℝ) (P : ℂ[X]) := √(sq q S P)

variable {q k : ℕ} {S : ℝ} {P Q : ℂ[X]}

theorem size_nn (q S P) : 0 ≤ size q S P := sqrt_nonneg _

theorem size_sq (hS : (q:ℝ) ≤ S) (P) : size q S P ^ 2 = sq q S P :=
  sq_sqrt (sq_nn hS P)

theorem size_scalar (q S) (a : ℂ) (P) : size q S (C a * P) = ‖a‖ * size q S P := by
  have h : sq q S (C a * P) = ‖a‖^2 * sq q S P := by
    simp only [sq,mass,coeff_C_mul,norm_mul,mul_pow,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  unfold size
  rw [h,sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]

private theorem sum_mass (hS : (q:ℝ) ≤ S) (P) :
    ∑ j ∈ range (q+1), √(mass q S P j)^2 = sq q S P := by
  apply sum_congr rfl
  intro j hj
  exact sq_sqrt (mul_nonneg (wt_nn hS (Nat.lt_succ_iff.mp (mem_range.mp hj))) (sq_nonneg _))

theorem size_add (hS : (q:ℝ) ≤ S) (P Q) :
    size q S (P + Q) ≤ size q S P + size q S Q := by
  have h := sum_mul_le_sqrt_mul_sqrt (range (q+1)) (fun i ↦ √(mass q S P i))
    (fun i ↦ √(mass q S Q i))
  rw [sum_mass hS,sum_mass hS] at h
  change _ ≤ size q S P * size q S Q at h
  refine sqrt_le_iff.mpr ⟨add_nonneg (size_nn ..) (size_nn ..),?_⟩
  calc
    _ ≤ ∑ j ∈ range (q+1), (mass q S P j+mass q S Q j+
        2*(√(mass q S P j)*√(mass q S Q j))) := by
      apply sum_le_sum
      intro j hj
      have hw := wt_nn hS (Nat.lt_succ_iff.mp (mem_range.mp hj))
      unfold mass
      rw [coeff_add,sqrt_mul hw,sqrt_mul hw,sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) hw).trans
      apply le_of_eq
      linear_combination (-2 * ‖P.coeff j‖ * ‖Q.coeff j‖) * (sq_sqrt hw)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
      change sq q S P + sq q S Q + _ ≤ _
      rw [← size_sq hS,← size_sq hS]
      linarith only [h]

def High (k : ℕ) (P : ℂ[X]) := ∀ j < k, P.coeff j = 0

theorem High.shift (h : High k P) : High k (X*P) := by
  rintro (_|j) hj
  · simp
  rw [coeff_X_mul]; exact h _ (by omega)

theorem shift (hS : (q:ℝ) ≤ S) (hP : P.natDegree < q) (h : High k P) :
    √((k:ℝ) + 1)*size q S P ≤ size q S (X*P) := by
  unfold size
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (sq_nn hS _)]
  rw [sq_sqrt (by positivity : (0:ℝ) ≤ k+1)]
  unfold sq
  rw [sum_range_succ,sum_range_succ' (mass q S (X*P)),
    show mass q S P q = 0 by simp [mass,coeff_eq_zero_of_natDegree_lt hP],
    show mass q S (X*P) 0 = 0 by simp [mass],add_zero,add_zero,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  by_cases hk : j < k
  · simp only [mass,h j hk,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (wt_nn hS hj') (sq_nonneg _)
  have hh : (k:ℝ)+1 ≤ ratio q S (j+1) := by
    apply le_trans _ (ratio_ge hS hj')
    push_cast
    gcongr; omega
  unfold mass
  rw [wt,coeff_X_mul,← mul_assoc,mul_comm ((k:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (wt_nn hS hj'.le))
    (sq_nonneg _)

end Laughlin.Jets
