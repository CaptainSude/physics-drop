import Laughlin.PolarEvaluation
import Laughlin.CoefficientAction

/-! # Removing an arbitrary orbital by coefficient extraction -/
noncomputable section
namespace Laughlin.Occupied.Polar
open MeasureTheory Real Finset Chart
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {n m q k j : ℕ} {i l : Fin (q+1)} {w : Space (q+1)}
  {μ : Measure ℂ} (M : Rim.Moments μ q) (D : Rim.Radial μ)
open Polynomial
variable {P : ℂ[X]} {z : Config n}

theorem expansion (t : ℂ) (z : Config n) (w : Space (q+1)) :
    Cut.chart _ (n+1) w (Fin.cons t z) =
      ∑ i, (scale i:ℂ)*Cut.chart _ n (erase i w) z * t^i.val := by
  rw [peel,lower_apply,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Cut.chart_scale,show curve q (Cut.site t) i = _ from basis_value i t]
  ring

theorem coefficient (i : Fin (q+1)) (h : ∀ t,
    evaluation _ (n+1) w (Fin.cons t z) = P.eval t) :
    P.coeff i.val = (count (n+1):ℂ)⁻¹ * (scale i:ℂ) * Cut.chart _ n (erase i w) z := by
  let a (l : Fin (q+1)) := (count (n+1):ℂ)⁻¹ * (scale l:ℂ) * Cut.chart _ n (erase l w) z
  have he : P = ∑ l, C (a l)*X^l.val := by
    apply Polynomial.funext
    intro t
    rw [← h,evaluated,expansion,mul_sum,eval_finset_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [eval_mul,eval_C,eval_pow,eval_X]
    unfold a
    ring
  rw [he,finset_sum_coeff,sum_eq_single_of_mem i (mem_univ _),coeff_C_mul_X_pow]
  · simp [a]
  intro l _ hl
  simp [Fin.val_inj,hl.symm]

theorem count_step (n : ℕ) : count (n+1) = √((n:ℝ)+1) * count n := by
  rw [count,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,sqrt_mul (by positivity)]
  rfl

theorem removal (i : Fin (q+1)) (h : ∀ t, evaluation _ (n+1) w (Fin.cons t z) = P.eval t) :
    evaluation _ n (erase i w) z = (Rim.scale q n i.val:ℂ) * P.coeff i.val := by
  have h₁ := Complex.ofReal_ne_zero.mpr (scale_pos i).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (count_pos n).ne'
  have h₃ : (↑(√((n:ℝ)+1)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [evaluated,coefficient i h,Rim.scale,sqrt_div (by positivity),count_step,
    Complex.ofReal_mul,Complex.ofReal_div,← show scale i = √(↑(q.choose i.val):ℝ) from rfl]
  field_simp

end Laughlin.Occupied.Polar
