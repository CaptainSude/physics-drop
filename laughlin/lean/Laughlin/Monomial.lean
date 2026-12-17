import Laughlin.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Dividing by a linear factor in a rotated spherical chart

The degree q section with coordinate ζ = √S w has monomial weights
S^j / (q choose j). We use their successive ratios, avoiding factorials.
The difference of two successive ratios is at least one for S ≥ q.
Completing the square before summing makes the estimate uniform even
for a zero of arbitrarily high multiplicity.
-/
noncomputable section
namespace Laughlin.Jets
open Finset Polynomial

def ratio (q : ℕ) (S : ℝ) (j : ℕ) := S * j / ((q:ℝ) + 1 - j)

def wt (q : ℕ) (S : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => wt q S j * ratio q S (j+1)

def mass (q : ℕ) (S : ℝ) (P : ℂ[X]) (j : ℕ) := wt q S j * ‖P.coeff j‖^2
def sq (q : ℕ) (S : ℝ) (P : ℂ[X]) := ∑ j ∈ range (q+1), mass q S P j

variable {q : ℕ} {S : ℝ} {P : ℂ[X]}

@[simp] theorem ratio_zero (q S) : ratio q S 0 = 0 := by simp [ratio]

theorem ratio_succ {j : ℕ} (hS : (q:ℝ) ≤ S) (hj : j < q) :
    ratio q S j + 1 ≤ ratio q S (j+1) := by
  have hj' : (j:ℝ) < q := by exact_mod_cast hj
  have h : 0 < (q:ℝ) - j := by linarith
  have hs := (Nat.cast_nonneg (α := ℝ) q).trans hS
  unfold ratio
  push_cast
  rw [show (q:ℝ) + 1 - (j+1) = q-j by ring,mul_add,mul_one,add_div]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) h (by linarith))
    ((one_le_div₀ h).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))

theorem ratio_ge {j : ℕ} (hS : (q:ℝ) ≤ S) (hj : j ≤ q) :
    (j:ℝ) ≤ ratio q S j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    exact (add_le_add_right (ih (by omega)) _).trans (ratio_succ hS hj)

theorem wt_nn {j : ℕ} (hS : (q:ℝ) ≤ S) (hj : j ≤ q) : 0 ≤ wt q S j := by
  induction j with
  | zero => simp [wt]
  | succ j ih => exact mul_nonneg (ih (by omega)) ((Nat.cast_nonneg _).trans (ratio_ge hS hj))

theorem sq_nn (hS : (q:ℝ) ≤ S) (P : ℂ[X]) : 0 ≤ sq q S P := by
  exact sum_nonneg fun j hj ↦ mul_nonneg
    (wt_nn hS (Nat.lt_succ_iff.mp (mem_range.mp hj))) (sq_nonneg _)

private theorem square_step (u v a : ℂ) (w x y : ℝ)
    (hw : 0 ≤ w) (hy : 0 ≤ y) (hxy : x + 1 ≤ y) :
    w * ‖u‖^2 + ((‖a‖^2-y)*(w*y*‖v‖^2) - (‖a‖^2-x)*(w*‖u‖^2)) ≤
      w*y*‖u-a*v‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le u (a*v)) 2
  rw [sq_abs,norm_mul] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg hw hy))
  linarith only [mul_nonneg hw (sq_nonneg (‖a‖*‖u‖-y*‖v‖)),
    mul_le_mul_of_nonneg_right hxy (mul_nonneg hw (sq_nonneg ‖u‖))]

theorem divide_linear (hS : (q:ℝ) ≤ S) (hP : P.natDegree < q) (a : ℂ) :
    sq q S P ≤ sq q S ((X-C a)*P) := by
  let c := fun j ↦ (‖a‖^2 - ratio q S j) * mass q S P j
  have h : ∑ j ∈ range q, (mass q S P j + (c (j+1) - c j)) ≤
      ∑ j ∈ range q, mass q S ((X-C a)*P) (j+1) := by
    apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    unfold c mass
    rw [wt,sub_mul X (C a),coeff_sub,coeff_X_mul,coeff_C_mul]
    exact square_step _ _ _ _ _ _ (wt_nn hS h.le)
      ((Nat.cast_nonneg _).trans (ratio_ge hS h)) (ratio_succ hS h)
  have hz : mass q S P q = 0 := by simp [mass,coeff_eq_zero_of_natDegree_lt hP]
  have hq : c q = 0 := by simp [c,hz]
  have h₀ : mass q S ((X-C a)*P) 0 = c 0 := by
    simp [c,mass,sub_mul,coeff_sub,mul_pow,wt]
  rw [sum_add_distrib,sum_range_sub,hq] at h
  unfold sq
  rw [sum_range_succ,hz,sum_range_succ' (mass q S ((X-C a)*P)),h₀]
  linarith

end Laughlin.Jets

