import Laughlin.Connection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The derivative of a squared half-chord in spinor coordinates -/
noncomputable section
namespace Laughlin.Chart
open Complex Filter
open scoped ComplexConjugate Topology

def metric (z : ℂ) := 1 + normSq z
def chord (z w : ℂ) := normSq (z-w) / (metric z * metric w)

theorem metric_pos (z : ℂ) : 0 < metric z := add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _)

theorem chord_pos {z w : ℂ} (h : z ≠ w) : 0 < chord z w :=
  div_pos (normSq_pos.mpr (sub_ne_zero.mpr h)) (mul_pos (metric_pos _) (metric_pos _))

variable {a b : ℝ → ℂ} {t : ℝ} {v u : ℂ}

theorem normSq_deriv (h : HasDerivAt a v t) :
    HasDerivAt (fun x ↦ normSq (a x)) (2 * (conj (a t) * v).re) t := by
  have hr : HasDerivAt (fun x ↦ (a x).re) v.re t := reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi : HasDerivAt (fun x ↦ (a x).im) v.im t := imCLM.hasFDerivAt.comp_hasDerivAt t h
  simp_rw [normSq_apply]
  refine ((hr.fun_mul hr).add (hi.fun_mul hi)).congr_deriv ?_
  simp only [mul_re,conj_re,conj_im]; ring

theorem metric_log_deriv (h : HasDerivAt a v t) :
    HasDerivAt (fun x ↦ Real.log (metric (a x))) (metricLog (a t) v) t :=
  ((normSq_deriv h).const_add 1).log (metric_pos _).ne'

theorem norm_log_deriv (h : HasDerivAt a v t) (hn : a t ≠ 0) :
    HasDerivAt (fun x ↦ Real.log (normSq (a x))) (2 * (v / a t).re) t := by
  refine ((normSq_deriv h).log (normSq_pos.mpr hn).ne').congr_deriv ?_
  rw [mul_re,conj_re,conj_im,div_re]
  ring

theorem log_chord (ha : HasDerivAt a v t) (hb : HasDerivAt b u t) (hne : a t ≠ b t) :
    HasDerivAt (fun x ↦ Real.log (chord (a x) (b x)))
      (pairLog (a t) (b t) v + pairLog (b t) (a t) u) t := by
  have h := (norm_log_deriv (ha.sub hb) (sub_ne_zero.mpr hne)).sub
    ((metric_log_deriv ha).add (metric_log_deriv hb))
  have hm : ContinuousAt (fun x ↦ a x-b x) t := ha.continuousAt.sub hb.continuousAt
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_)
  · filter_upwards [hm.eventually_ne (sub_ne_zero.mpr hne)] with x hx
    rw [chord,Real.log_div (normSq_pos.mpr hx).ne' (mul_pos (metric_pos _) (metric_pos _)).ne',
      Real.log_mul (metric_pos _).ne' (metric_pos _).ne']
    rfl
  · rw [Pi.sub_apply,pairLog,pairLog,← neg_sub (a t) (b t),div_neg,sub_div,sub_re,neg_re]
    ring

end Laughlin.Chart
