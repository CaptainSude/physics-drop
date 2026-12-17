import Laughlin.LimitOvershoot
import Mathlib.Analysis.Complex.Liouville

/-! # A uniform second-derivative bound in magnetic coordinates -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

variable {m : ℕ} {g : ℝ} {p : Bool}

theorem entire_bound {r : ℕ → ℝ} (hr : ∀ j, r j ∈ Icc (0:ℝ) 1) (z : ℂ) :
    ‖entire r z‖ ≤ Real.exp ‖z‖ := by
  rw [Real.exp_eq_exp_ℝ,← (NormedSpace.expSeries_div_hasSum_exp ℝ ‖z‖).tsum_eq]
  apply (norm_tsum_le_tsum_norm (summable_entire hr z).norm).trans
  exact (summable_entire hr z).norm.tsum_le_tsum
    (fun j ↦ majorant (by unfold flat; positivity) le_rfl (hr j) le_rfl)
    (Real.summable_pow_div_factorial ‖z‖)

theorem Uniform.strip (H : Uniform m C g) (p : Bool) {z : ℂ}
    (hu : 0 ≤ u) (hz : ‖z-u‖ ≤ 2) :
    ‖extension m p z‖ ≤ constant p * Real.exp 12 := by
  rw [extension,norm_mul,Complex.norm_of_nonneg (pos_constant p).le]
  apply mul_le_mul_of_nonneg_left _ (pos_constant p).le
  rw [poisson,norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left (entire_bound (H.interval p) _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,Complex.neg_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,norm_mul,Complex.norm_ofNat]
  have hh := norm_le_norm_sub_add z (u:ℂ)
  have hr := Complex.re_le_norm ((u:ℂ) - z)
  rw [Complex.norm_of_nonneg hu] at hh
  rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at hr
  linarith only [hz,hr,hh]

theorem second_bound {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (hu : ∀ z : ℂ, ‖z-u‖ ≤ 2 → ‖h z‖ ≤ M) :
    |deriv (deriv (realPart h)) u| ≤ M := by
  have h₁ : Differentiable ℂ (deriv h) := fun z ↦ (hd.analyticAt z).deriv.differentiableAt
  have he : deriv (realPart h) = realPart (deriv h) := by
    funext t; exact (hd (t:ℂ)).hasDerivAt.real_of_complex.deriv
  rw [he, show deriv (realPart (deriv h)) u = (deriv (deriv h) u).re from
    (h₁ (u:ℂ)).hasDerivAt.real_of_complex.deriv]
  apply (Complex.abs_re_le_norm _).trans
  suffices ‖deriv (deriv h) u‖ ≤ M / 1 by simpa
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one h₁.diffContOnCl
  intro z hz
  suffices ‖deriv h z‖ ≤ M / 1 by simpa
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl
  intro w hw
  apply hu
  change ‖z-u‖ = 1 at hz
  change ‖w-z‖ = 1 at hw
  exact (norm_sub_le_norm_sub_add_norm_sub w z (u:ℂ)).trans (by rw [hw,hz]; norm_num)

theorem Uniform.second (H : Uniform m C g) (p : Bool) (hu : 0 ≤ u) :
    |deriv (deriv (curve m p)) u| ≤ constant p * Real.exp 12 :=
  second_bound (H.normal p).holomorphic (fun _ ↦ H.strip p hu)

theorem Uniform.smooth_derivative (H : Uniform m C g) (p : Bool) :
    Differentiable ℝ (deriv (curve m p)) := by
  have h := (H.normal p).holomorphic
  have he : deriv (curve m p) = realPart (deriv (extension m p)) := by
    funext t; exact (h (t:ℂ)).hasDerivAt.real_of_complex.deriv
  rw [he]
  exact fun x ↦ (h.analyticAt (x:ℂ)).deriv.differentiableAt.hasDerivAt.real_of_complex.differentiableAt

end Laughlin.Rim
