import Laughlin.MagneticTail

/-! # An exponential bound after radial integration -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
variable {C U : ℝ}

def scaleError (c C u : ℝ) := C*exp (-c*√u)
def radialCost (c C : ℝ) := (4*C*powerCost c 1)/c

theorem radial_pos (hc : 0 < c) (hC : 0 < C) : 0 < radialCost c C :=
  div_pos (mul_pos (by positivity) (powerCost_pos hc _)) hc

theorem radial_limit (hc : 0 < c) (C : ℝ) : Tendsto (scaleError c C) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ ↦ √x) atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (b^2)] with x hx
    exact (le_abs_self b).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hx)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop hc)).const_mul C
  simpa only [mul_zero,Function.comp_def,← neg_mul,scaleError] using he

theorem primitive_error (hc : 0 < c) (C : ℝ) (hu : 0 < u) :
    HasDerivAt (fun x ↦ -scaleError (c/2) (radialCost c C) x)
      (scaleError (c/2) (C*powerCost c 1) u / √u) u := by
  have hd := ((hasDerivAt_id' u).sqrt hu.ne').const_mul (-(c/2))
  apply (hd.exp.const_mul (radialCost c C)).neg.congr_deriv
  unfold scaleError radialCost
  have hs := sqrt_pos.mpr hu
  field_simp
  ring

theorem integrated_error (hc : 0 < c) (hC : 0 < C) (hu : 0 < u) (hv : u ≤ v)
    (hf : Continuous f) (he : ∀ x ∈ Icc u v, |f x| ≤ scaleError c C x) :
    |∫ x in u..v, f x| ≤ scaleError (c/2) (radialCost c C) u := by
  let g := fun x ↦ scaleError (c/2) (C*powerCost c 1) x / √x
  have h₁ : IntervalIntegrable g volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv]
    refine ContinuousOn.div (f := scaleError (c/2) (C*powerCost c 1)) (g := fun x ↦ √x)
      ?_ (continuous_sqrt.continuousOn) (fun x hx ↦ (sqrt_pos.mpr (hu.trans_le hx.1)).ne')
    unfold scaleError
    fun_prop
  have h₂ (x) (hx : x ∈ Icc u v) : |f x| ≤ g x := by
    have hp := sqrt_pos.mpr (hu.trans_le hx.1)
    refine (he x hx).trans ((le_div_iff₀ hp).mpr ?_)
    simp only [scaleError,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    simpa only [pow_one] using reserve hc hp.le le_rfl 1
  refine (intervalIntegral.abs_integral_le_integral_abs hv).trans
    ((intervalIntegral.integral_mono_on hv (hf.abs.intervalIntegrable ..) h₁ h₂).trans ?_)
  have hd (x) (hx : x ∈ uIcc u v) :
      HasDerivAt (fun x ↦ -scaleError (c/2) (radialCost c C) x) (g x) x :=
    primitive_error hc C (hu.trans_le ((uIcc_of_le hv) ▸ hx : x ∈ Icc u v).1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h₁]
  have hp : 0 < scaleError (c/2) (radialCost c C) v :=
    mul_pos (radial_pos hc hC) (exp_pos _)
  linarith only [hp]

end Laughlin.Guest
