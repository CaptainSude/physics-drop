import Laughlin.FlatLog

/-! # Angular motion of a planar triple about m coalescing holes -/
noncomputable section
namespace Laughlin.Rim
open Chart Chart.Group MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
variable {n m : ℕ} {y z : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}

variable (S : Section V J n (m+3)) (W : FlatNorm S)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)

include W in
theorem flat_log_norm (hu : 0 < u) (he : ‖y‖^2 = 3*u) :
    log (‖S.vector (clusters m 0 y)‖^2) =
    log (flatProfile m n u) - log (originScale S W) + 3*u - m*log (3*u) := by
  have hf := planar_ident S W y
  rw [he,mul_div_cancel_left₀ _ (by norm_num)] at hf
  have h := scale_pos S W
  rw [hf,log_mul (by positivity) (pow_pos (section_ne ..) _).ne',
    log_mul (by positivity) (by positivity),log_mul h.ne' (by positivity),log_exp,log_pow (3*u) m]
  ring

def inwardArea (u s : ℝ) := (1-s)^2*u

@[simp] theorem inward_zero (u) : inwardArea u 0 = u := by simp [inwardArea]

theorem shrink_radial (he : ‖y‖^2 = 3*u) (t) :
    ‖shrink y t‖^2 = 3*inwardArea u t := by
  rw [shrink,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,he,inwardArea]; ring

theorem inward_deriv (u) : HasDerivAt (inwardArea u) (-2*u) 0 := by
  apply ((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).mul_const u).congr_deriv
  norm_num

variable [FiniteDimensional ℝ E]

include W skew in
theorem flat_raw (hu : 0 < u) (he : ‖y‖^2 = 3*u) :
    raw S 0 y = beta m (flatProfile m n) u - 3*u := by
  have hr := S.derivative_identity skew (inward m 0 y) (origin ..)
    (pow_pos (section_ne S _) 2)
  have h := inward_deriv u
  have hd := flat_log m n hu
  conv at hd => arg 3; rw [← inward_zero u]
  have hp := h.const_mul 3
  have hl := hp.log (by rw [inward_zero]; positivity)
  have hv := (((hd.comp 0 h).sub_const (log (originScale S W))).add hp).sub (hl.const_mul (m:ℝ))
  have hh := hr.unique (hv.congr_of_eventuallyEq (by
    filter_upwards [gt_mem_nhds zero_lt_one] with t ht
    have ht' : 0 < inwardArea u t := mul_pos (pow_pos (sub_pos.mpr ht) _) hu
    simpa only [movingIn,shrink, mul_zero,Function.comp_apply,Pi.add_apply,Pi.sub_apply] using
      flat_log_norm S W ht' (shrink_radial he t)))
  rw [inward_zero] at hh
  rw [beta,if_neg hu.ne']
  unfold raw
  have ht : 3*(-2*u)/(3*u) = -2 := by field_simp
  rw [ht] at hh
  linarith only [hh]

end Laughlin.Rim
