import Laughlin.Loop

/-! # Integrating the geometric and statistical parts along a braid -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
namespace Loop
variable (P : Loop z)
include P

theorem potential : Continuous (field z) := by
  unfold field Chart.area
  apply continuous_finset_sum
  intro i _
  exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp (P.point i)).mul
    (P.vector i))).div (continuous_const.add (Complex.continuous_normSq.comp (P.point i)))
      (fun t ↦ (metric_pos (z t i)).ne')

theorem winding : Continuous (turn z) := by
  unfold turn Chart.winding
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  by_cases he : i = j
  · subst j; simp; exact continuous_const
  exact Complex.continuous_im.comp ((P.vector i).div ((P.point i).sub (P.point j))
    (fun t ↦ sub_ne_zero.mpr (fun h ↦ he (P.distinct t h))))

theorem integrated (N : ℕ) :
    angle (fun t ↦ modelConnection N (z t) (speed z t)) = angleAt N z := by
  let k := -((N:ℝ)+((m:ℝ)-1)/3)
  change angle (fun t ↦ k*field z t + turn z t/3) = _
  rw [angle,intervalIntegral.integral_add ((P.potential.intervalIntegrable _ _).const_mul k)
    ((P.winding.intervalIntegrable _ _).div_const 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div]
  rfl

theorem accuracy {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, |f t - modelConnection N (z t) (speed z t)| ≤ ε) :
    ‖phase (angle f) - phase (angleAt N z)‖ ≤ 2*ε := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t ↦ f t - modelConnection N (z t) (speed z t))
    (C := ε) (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le zero_le_one] at ht
      exact h t ⟨ht.1.le,ht.2⟩)
  have hm : Continuous (fun t ↦ modelConnection N (z t) (speed z t)) :=
    (continuous_const.mul P.potential).add (P.winding.div_const _)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    Real.norm_eq_abs] at hh
  rw [← P.integrated]
  exact (phase_lipschitz _ _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [angle,sub_zero,abs_one,mul_one,one_mul] using hh) zero_le_two)

end Loop
end Laughlin.Braid
