import Laughlin.PlaneArea

/-! # Area of a slice in squared-radius coordinates -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Metric
open scoped ENNReal
variable {r s t a b : ℝ} {v w z : ℂ}

def slice (a b : ℝ) := {z : ℂ | a ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ b}

theorem slice_area (ha : 0 ≤ a) (b : ℝ) :
    volume (slice a b) = ENNReal.ofReal (b-a) * volume (ball (0:ℂ) 1) := by
  by_cases h : a ≤ b
  · have hb := ha.trans h
    have he : slice a b = closedBall 0 (√b) \ ball 0 (√a) := by
      ext z
      simp only [slice,Set.mem_setOf_eq,Set.mem_diff,mem_ball,mem_closedBall,
        dist_zero_right,le_sqrt (norm_nonneg _) hb,lt_sqrt (norm_nonneg _),not_lt]
      exact and_comm
    have hi : ball (0:ℂ) (√a) ⊆ closedBall 0 (√b) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (sqrt_le_sqrt h))
    rw [he,measure_diff hi measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_closedBall _ _ (sqrt_nonneg _),Measure.addHaar_ball _ _ (sqrt_nonneg _),
      Complex.finrank_real_complex,sq_sqrt ha,sq_sqrt hb,ENNReal.ofReal_sub _ ha,
      ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne)]
  have he : slice a b = ∅ := Set.eq_empty_of_forall_notMem fun _ hx ↦ h (hx.1.trans hx.2)
  rw [he,measure_empty,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),zero_mul]

end Laughlin.Occupied.Globe
