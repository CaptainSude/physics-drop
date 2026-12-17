import Laughlin.PaceDirection
import Laughlin.DriveSolution
import Laughlin.Statistics

/-! # The readout with a new timing has the same limiting phase up to orientation -/
noncomputable section
namespace Laughlin
open Dynamics Set Braid Real Filter
attribute [local instance] Run.normed Run.inner Run.finite
variable {n : ℕ} {s : Scale} {z v : ℝ → Chart.Config 2}
  {f g : ℝ → ℝ} {r b A B K T : ℝ} {d : Direction}

def Dynamics.Motion.observation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : Motion E) (ht : 0 < T) :=
  overlap (U.w 0) (U.J (U.w 0)) ((U.evolution ht).u 1)

def Run.timed (R : Run n s z v K (A*√n) (A*n) T) (h : Timing f) :=
  (R.A.timed h).observation R.S.pos

theorem Run.timing (R : Run n s z v K (A*√n) (A*n) T)
    (ha : 0 ≤ A) (hn : 1 ≤ (n:ℝ)) (p : Pace B f) (hf : d.endpoints f) :
    ‖d.correct (R.timed p.toTiming) - phase (angle R.F.berry)‖ ≤
      timeCost (cost K 2) (dilation B A) * (n/T) := by
  let U := R.A.timed p.toTiming
  rw [← R.F.holonomy R.in_line,← d.finish R.F hf,d.distance]
  have hb := R.bound.timed p ha hn
  change ‖overlap (U.w 0) (U.J (U.w 0)) ((U.evolution R.S.pos).u 1) -
    overlap (U.w 0) (U.J (U.w 0)) (U.w 1)‖ ≤ _
  rw [overlap_sub]
  refine (overlap_le (U.unit _) ((U.iso _).trans (U.unit 0))
    (R.F.orthogonal _) _).trans (((U.evolution R.S.pos).adiabatic hb).trans ?_)
  exact error_on_paths (dilation_nonneg p.large ha) hn R.S.pos

end Laughlin
