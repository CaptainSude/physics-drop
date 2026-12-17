import Laughlin.LimitVariance

/-! # The analytic exchange angle and its derivative -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}
variable {z : ℂ} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

def correction (f : ℝ → ℝ) (s : ℝ) := euler f s / f s
def alpha (s : ℝ) := s/2 - correction G s

theorem correction_slope {f : ℝ → ℝ} (h : AnalyticAt ℝ f s) (hf : f s ≠ 0) :
    s * deriv (correction f) s = variance f s / f s^2 := by
  have hd := (analytic_euler h).differentiableAt.hasDerivAt.fun_div
    h.differentiableAt.hasDerivAt hf
  rw [show deriv (correction f) s = _ from hd.deriv,variance]
  simp only [euler]
  ring

namespace Bounds
variable (P : Bounds L)
include P

theorem real_analytic (s) : AnalyticAt ℝ alpha s :=
  (analyticAt_id.div (analyticAt_const (v := (2:ℝ))) (by norm_num)).sub
    ((analytic_euler (P.analytic s)).div (P.analytic s) (P.pos s).ne')

theorem derivative (s) : deriv alpha s = 1/2 - deriv (correction G) s := by
  have h := (analytic_euler (P.analytic s)).div (P.analytic s) (P.pos s).ne'
  exact (((hasDerivAt_id' s).div_const 2).sub h.differentiableAt.hasDerivAt).deriv

theorem slope (hs : 0 < s) : deriv alpha s < 1/2 := by
  rw [P.derivative,sub_lt_self_iff]
  apply pos_of_mul_pos_right _ hs.le
  rw [correction_slope (P.analytic s) (P.pos s).ne']
  exact div_pos (P.strict hs) (pow_pos (P.pos s) _)

end Bounds

theorem Approach.exchange (A : Approach L a) (P : Bounds L) (s) :
    Tendsto (fun n ↦ s/2 - correction (curves a n) s) atTop (𝓝 (alpha s)) :=
  tendsto_const_nhds.sub (((A.first P s).const_mul s).div (A.value P s) (P.pos s).ne')

theorem alpha_zero : alpha 0 = 0 := by simp [alpha,correction,euler]

end Laughlin.Split
