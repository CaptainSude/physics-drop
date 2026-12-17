import Laughlin.ChartNorm

/-!
# Moving two zeros at fixed midpoint

Writing both pairs as ±a and ±b in one chart cancels the linear term
identically. After discarding k low coefficients, the error of the
multiplier is of order 1/(k+1), uniformly in the flux.
-/
noncomputable section
open Polynomial Real
namespace Laughlin.Jets

def quad (a : ℂ) : ℂ[X] := X^2 - C (a^2)
def stretch (U : ℝ) := 1 + 2*U^2
def cost (U : ℝ) := 2*U^2 * stretch U

variable {q k : ℕ} {S U : ℝ} {a b : ℂ} {P : ℂ[X]}

theorem stretch_ge (U) : 1 ≤ stretch U := by unfold stretch; nlinarith [sq_nonneg U]
theorem stretch_pos (U) : 0 < stretch U := zero_lt_one.trans_le (stretch_ge _)
theorem cost_nn (U) : 0 ≤ cost U := mul_nonneg (by positivity) (stretch_pos _).le

theorem quad_factors (a : ℂ) : quad a = (X-C a)*(X-C (-a)) := by
  simp only [quad,map_neg,map_pow]; ring

theorem quad_degree (a : ℂ) : (quad a).natDegree = 2 := by
  rw [quad_factors,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
  simp

theorem divide_quad (hS : (q:ℝ) ≤ S) (hP : P.natDegree + 2 ≤ q) (a : ℂ) :
    size q S P ≤ size q S (quad a * P) := by
  rw [quad_factors,mul_assoc]
  apply sqrt_le_sqrt
  apply (divide_linear hS (by omega : P.natDegree < q) (-a)).trans
  apply divide_linear hS
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_X_sub_C]; omega

private theorem difference (hS : (q:ℝ) ≤ S) (P : ℂ[X]) (a b : ℂ) :
    size q S (quad a * P) ≤ size q S (quad b * P) + ‖b^2-a^2‖*size q S P := by
  rw [show quad a * P = quad b * P + C (b^2-a^2) * P by simp only [quad,map_sub]; ring,
    ← size_scalar]
  exact size_add hS _ _

private theorem dbound (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) : ‖b^2-a^2‖ ≤ 2*U^2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_pow,two_mul]
  gcongr

theorem compare (hS : (q:ℝ) ≤ S) (hP : P.natDegree + 2 ≤ q)
    (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) :
    size q S (quad a * P) ≤ stretch U * size q S (quad b * P) := by
  apply (difference hS P a b).trans
  unfold stretch; rw [add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_mul (dbound ha hb) (divide_quad hS hP b)
    (size_nn ..) (by positivity))

theorem shift_twice (hS : (q:ℝ) ≤ S) (hP : P.natDegree + 2 ≤ q) (h : High k P) :
    ((k:ℝ)+1)*size q S P ≤ size q S (X^2 * P) := by
  have h' : (X*P).natDegree < q := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X]; omega
  rw [pow_two,mul_assoc]
  apply le_trans _ (shift hS h' h.shift)
  have h₀ := mul_le_mul_of_nonneg_left (shift hS (by omega) h)
    (sqrt_nonneg ((k:ℝ)+1))
  rw [← mul_assoc,Real.mul_self_sqrt (by positivity)] at h₀
  exact h₀

theorem high_error (hS : (q:ℝ) ≤ S) (hP : P.natDegree + 2 ≤ q)
    (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (h : High k P) :
    ((k:ℝ)+1)*|size q S (quad a * P) - size q S (quad b * P)| ≤
      cost U * size q S (quad b * P) := by
  have hd : |size q S (quad a * P) - size q S (quad b * P)| ≤ 2*U^2 * size q S P := by
    have h₁ := (difference hS P a b).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (dbound ha hb) (size_nn ..)))
    have h₂ := (difference hS P b a).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (dbound hb ha) (size_nn ..)))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hx := compare hS hP (show ‖(0:ℂ)‖ ≤ U by rw [norm_zero]; exact (norm_nonneg _).trans ha) hb
  simp only [quad,zero_pow (by decide : 2 ≠ 0),map_zero,sub_zero] at hx
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (k:ℝ)+1)).trans
  rw [mul_left_comm,cost,mul_assoc (2*U^2) (stretch U)]
  exact mul_le_mul_of_nonneg_left ((shift_twice hS hP h).trans hx) (by positivity : 0 ≤ 2*U^2)

end Laughlin.Jets

