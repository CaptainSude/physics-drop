import Laughlin.HolomorphicForce
import Laughlin.ProfileDerivative

/-!
# Radial variation conjugate to a simultaneous rotation

Let R be the fraction of spherical area in the cap centered on the
rotation axis. The angular velocity is i z and its complex rotation
is −z.  The two caps give the correction to the flat radial derivative.
-/
noncomputable section
namespace Laughlin.Chart.Group
open MeasureTheory Real Filter Tracer Tracer.Plasma Sphere Finset
open scoped RealInnerProductSpace ComplexConjugate Topology

variable {n m : ℕ} {z w : ℂ} {u t : ℝ}

def R (z : ℂ) := Complex.normSq z / metric z
def compression (z w : ℂ) := 1 - R z - R w
def shrink (z : ℂ) (t : ℝ) := ((1-t:ℝ):ℂ)*z

@[simp] theorem shrink_zero (z : ℂ) : shrink z 0 = z := by simp [shrink]

theorem velocity_in (z : ℂ) : HasDerivAt (shrink z) (-z) (0:ℝ) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using (((hasDerivAt_id' (0:ℝ)).const_sub 1).ofReal_comp.mul_const z)

theorem metric_in (z : ℂ) :
    HasDerivAt (fun s ↦ log (metric (shrink z s))) (-2*R z) (0:ℝ) := by
  refine (metric_log_deriv (velocity_in z)).congr_deriv ?_
  rw [shrink_zero,metricLog,mul_neg,mul_comm (conj z),Complex.mul_conj,Complex.neg_re,Complex.ofReal_re,R,metric]
  ring

theorem log_in (h : z ≠ w) :
    HasDerivAt (fun s ↦ log (chord (shrink z s) (shrink w s)))
      (-2*compression z w) (0:ℝ) := by
  have hz := (metric_log_deriv (velocity_in z)).unique (metric_in z)
  have hw := (metric_log_deriv (velocity_in w)).unique (metric_in w)
  have he : (-z)/(z-w)+(-w)/(w-z) = -1 := by
    rw [← neg_sub z w,neg_div_neg_eq,← add_div,show -z+w=-(z-w) by ring,neg_div,
      div_self (sub_ne_zero.mpr h)]
  have hr := congrArg Complex.re he
  rw [Complex.add_re,Complex.neg_re,Complex.one_re] at hr
  have hd := log_chord (velocity_in z) (velocity_in w) (by simpa)
  apply hd.congr_deriv
  rw [shrink_zero] at hz hw
  simp only [pairLog,hz,hw,shrink_zero,compression]
  linarith only [hr]

theorem chord_in (h : z ≠ w) :
    HasDerivAt (fun s ↦ chord (shrink z s) (shrink w s))
      (-2*compression z w * chord z w) (0:ℝ) := by
  have hp : 0 < chord (shrink z 0) (shrink w 0) := by simpa using chord_pos h
  refine ((log_in h).exp.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [exp_log hp,shrink_zero,shrink_zero,mul_comm]
  filter_upwards [gt_mem_nhds zero_lt_one] with x hx
  refine (exp_log (chord_pos (fun e ↦ h ?_))).symm
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx).ne') e

end Laughlin.Chart.Group
