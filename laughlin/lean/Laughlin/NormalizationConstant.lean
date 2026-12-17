import Laughlin.NormalizeTail

/-! # A strictly positive constant in the large-separation asymptotic -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Guest
variable {L c A v r : ℝ}

def renormalized (s : ℝ) := log (G s) - s/2 + log s/3
def remainderTerm (s : ℝ) := (1/3 - alpha s) / max 1 s
def leading (K s : ℝ) := K * exp (s/2) * s^(-(1:ℝ)/3)

theorem derivative_tail (H : Tail alpha (1/3)) : Tail remainderTerm 0 := by
  obtain ⟨c,A,hc,hA,h⟩ := H
  refine ⟨c,A,hc,hA,?_⟩
  filter_upwards [h] with s hs
  rw [sub_zero,remainderTerm,abs_div,abs_sub_comm,abs_of_pos (by positivity : 0 < max 1 s)]
  exact (div_le_self (abs_nonneg _) (le_max_left ..)).trans hs

namespace Bounds
variable (P : Bounds L)
include P

theorem renorm_deriv (hs : 1 ≤ s) : HasDerivAt renormalized (remainderTerm s) s := by
  have hp := zero_lt_one.trans_le hs
  apply ((((P.analytic s).differentiableAt.hasDerivAt.log (P.pos s).ne').sub
    ((hasDerivAt_id' s).div_const 2)).add ((Real.hasDerivAt_log hp.ne').div_const 3)).congr_deriv
  rw [remainderTerm,max_eq_right hs,alpha,correction,euler]
  have hh := P.pos s
  field_simp
  ring

theorem ratio_leading (a : ℝ) (hs : 0 < s) :
    G s / leading (exp a) s = exp (renormalized s-a) := by
  rw [leading,rpow_def_of_pos hs,← exp_add,← exp_add,← exp_log (P.pos s),← exp_sub]
  rw [renormalized]
  congr 1; ring

theorem asymptotic (H : Tail alpha (1/3)) :
    ∃ K > 0, Tail (fun s ↦ G s / leading K s) 1 := by
  have ha : Continuous alpha := continuous_iff_continuousAt.mpr
    fun s ↦ (P.real_analytic s).continuousAt
  have hr : Continuous remainderTerm := (continuous_const.sub ha).div
    (continuous_const.max continuous_id) (fun s ↦ ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))
  obtain ⟨a,c,A,hc,hA,h⟩ := integrated_tail (f := renormalized) hr (derivative_tail H)
    ((eventually_ge_atTop 1).mono fun _ hs ↦ P.renorm_deriv hs)
  refine ⟨exp a,exp_pos _,c,2*A,hc,by positivity,?_⟩
  filter_upwards [h,(radial_limit hc A).eventually_le_const zero_lt_one,
    eventually_gt_atTop 0] with s hs ht hu
  rw [P.ratio_leading a hu]
  exact (Real.abs_exp_sub_one_le (hs.trans ht)).trans
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc ..).symm)

end Bounds
end Laughlin.Split
