import Laughlin.Heisenberg

/-!
# Extracting the two real-time signals

Taking both signs of time cancels the unwanted part of a complex matrix
element. In particular no reality condition is imposed on its individual
positive-frequency coefficients.
-/
noncomputable section
namespace Laughlin.Transport
open Real Finset Resolution
open scoped RealInnerProductSpace Classical

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}

def minus {R : Type*} [Ring R] (A B : R) := A*B - B*A
def plus {R : Type*} [Ring R] (A B : R) := A*B + B*A

namespace Flow
variable (U : Flow S) {w : E}

theorem even (t : ℝ) (x y) :
    ⟪x,U.Q t y⟫ + ⟪x,U.Q (-t) y⟫ = 2 * Pole.cosine univ S.ω (S.atom x y) t := by
  rw [U.expansion,U.expansion,inner_sum,inner_sum,← sum_add_distrib,Pole.cosine,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [apply_R,mul_neg,cos_neg,sin_neg,inner_add_right,real_inner_smul_right,atom]
  ring

theorem odd (t : ℝ) (x y) :
    ⟪U.J x,U.Q t y⟫ - ⟪U.J x,U.Q (-t) y⟫ =
      2 * Pole.sine (excited α) S.ω (S.atom x y) t := by
  rw [U.expansion,U.expansion,inner_sum,inner_sum,← sum_sub_distrib,
    Pole.sine,excited,sum_erase_eq_sub (mem_univ (0:α)),S.atZero,zero_mul,sin_zero,mul_zero,
    sub_zero,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [apply_R,mul_neg,cos_neg,sin_neg,inner_add_right,real_inner_smul_right,U.unitary,atom]
  ring

theorem stationary (t : ℝ) (hw : w ∈ F) : U.Q t (U.J w) = U.J w := by
  rw [← U.J_commutes,U.ground t hw]

theorem measurement (t : ℝ) (hw : w ∈ F) {A B : Op E}
    (ha : ∀ z, ⟪U.J w,A z⟫ = ⟪U.J (A w),z⟫)
    (hb : ∀ z, ⟪U.J w,B z⟫ = ⟪U.J (B w),z⟫) :
    ⟪U.J w,minus A (U.τ t B) w⟫ = ⟪U.J (A w),U.Q t (B w)⟫ - ⟪U.J (B w),U.Q (-t) (A w)⟫ := by
  rw [minus,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_right,ha,U.action,U.ground _ hw,U.action,
    real_inner_comm _ (U.J w),U.adj,U.stationary _ hw,real_inner_comm (U.J w),hb]

theorem sine_signal (t : ℝ) (hw : w ∈ F) {A B : Op E}
    (ha : ∀ z, ⟪U.J w,A z⟫ = ⟪U.J (A w),z⟫)
    (hb : ∀ z, ⟪U.J w,B z⟫ = ⟪U.J (B w),z⟫) :
    ⟪U.J w,minus A (U.τ t B) w⟫ - ⟪U.J w,minus A (U.τ (-t) B) w⟫ =
      4 * Pole.sine (excited α) S.ω (S.atom (A w) (B w)) t := by
  rw [U.measurement _ hw ha hb,U.measurement _ hw ha hb,neg_neg]
  have h := U.odd t (B w) (A w)
  rw [show S.atom (B w) (A w) = S.atom (A w) (B w) from funext (S.atom_sym _ _)] at h
  linarith only [U.odd t (A w) (B w),h]

omit [FiniteDimensional ℝ E] in
theorem matrix_bound (x y : E) (A : Op E) :
    |⟪x,A y⟫| ≤ ‖A‖ * (‖x‖ * ‖y‖) := by
  apply (abs_real_inner_le_norm _ _).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)

theorem sine_bound (t : ℝ) (hw : w ∈ F) (hu : ‖w‖ = 1) {A B : Op E}
    (ha : ∀ z, ⟪U.J w,A z⟫ = ⟪U.J (A w),z⟫)
    (hb : ∀ z, ⟪U.J w,B z⟫ = ⟪U.J (B w),z⟫) {c : ℝ}
    (hp : ‖minus A (U.τ t B)‖ ≤ c) (hn : ‖minus A (U.τ (-t) B)‖ ≤ c) :
    |Pole.sine (excited α) S.ω (S.atom (A w) (B w)) t| ≤ c := by
  have h (X : Op E) : |⟪U.J w,X w⟫| ≤ ‖X‖ := by
    simpa only [U.norm_J,hu,mul_one] using matrix_bound (U.J w) w X
  have he := (abs_sub _ _).trans (add_le_add ((h _).trans hp) ((h _).trans hn))
  rw [U.sine_signal t hw ha hb,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at he
  linarith only [he,(norm_nonneg _).trans hp]

end Flow
end Laughlin.Transport
