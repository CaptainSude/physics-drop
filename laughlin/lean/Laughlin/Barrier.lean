import Laughlin.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A bound for a chain of first-order resolvents

For a bounded solution of g' = (2v+r) g − 2v f the upper barrier for
f costs at most a factor two for g, uniformly in r ≥ 0. This replaces
the time integrations in a spectral filter by a comparison argument.
-/
noncomputable section
namespace Laughlin.Pole
open Real Set Filter
open scoped Topology

variable {v r A L : ℝ} {f g : ℝ → ℝ}

private theorem decay {v : ℝ} (hv : 0 < v) :
    Tendsto (fun t ↦ exp (-(v*t))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hv)

private theorem decay_derivative (v t : ℝ) :
    HasDerivAt (fun s ↦ exp (-(v*s))) (exp (-(v*t)) * -v) t := by
  simpa using ((hasDerivAt_id' t).const_mul v).neg.exp

private theorem upper (hv : 0 < v) (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hf : ∀ t, 0 ≤ t → f t ≤ A * exp (v*t))
    (hg : ∀ t, HasDerivAt g ((2*v+r)*g t - 2*v*f t) t)
    (hb : ∀ t, |g t| ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    g t ≤ 2*A * exp (v*t) := by
  let F := fun s ↦ exp (-((2*v+r)*s)) * g s - 2*A * exp (-((v+r)*s))
  have hd (s) : HasDerivAt F
      (exp (-((2*v+r)*s))*(2*(v+r)*A*exp (v*s)-2*v*f s)) s := by
    refine (((decay_derivative (2*v+r) s).fun_mul (hg s)).sub
      ((decay_derivative (v+r) s).const_mul (2*A))).congr_deriv ?_
    rw [show -((v+r)*s) = -((2*v+r)*s) + v*s by ring,exp_add]
    ring
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    apply mul_nonneg (exp_pos _).le
    have h := mul_le_mul_of_nonneg_left (hf s (interior_subset hs)) (show 0 ≤ 2*v by positivity)
    linarith only [h,show 0 ≤ r*A*exp (v*s) by positivity]
  have hb' : Tendsto (fun s ↦ exp (-((2*v+r)*s)) * g s) atTop (𝓝 0) := by
    apply (decay (v := 2*v+r) (by positivity)).zero_mul_isBoundedUnder_le
    refine ⟨L,?_⟩
    rw [eventually_map]
    exact Eventually.of_forall fun s ↦ by simpa using hb s
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using hb'.sub
      ((decay (v := v+r) (by positivity)).const_mul (2*A))
  have h := ge_of_tendsto hlim ((eventually_ge_atTop t).mono fun s hs ↦
    hm ht (ht.trans hs) hs)
  unfold F at h
  rw [sub_nonpos,show -((v+r)*t) = -((2*v+r)*t) + v*t by ring,exp_add,
    mul_left_comm (2*A)] at h
  exact le_of_mul_le_mul_left h (exp_pos _)

theorem barrier (hv : 0 < v) (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hf : ∀ t, 0 ≤ t → |f t| ≤ A * exp (v*t))
    (hg : ∀ t, HasDerivAt g ((2*v+r)*g t - 2*v*f t) t)
    (hb : ∀ t, |g t| ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    |g t| ≤ 2*A * exp (v*t) := by
  rw [abs_le']
  refine ⟨upper hv hr ha (fun s hs ↦ (le_abs_self _).trans (hf s hs)) hg hb t ht,
    upper (f := fun s ↦ -f s) (g := fun s ↦ -g s) (L := L) hv hr ha
      (fun s hs ↦ (neg_le_abs _).trans (hf s hs)) ?_ (fun s ↦ by simpa using hb s) t ht⟩
  exact fun s ↦ (hg s).neg.congr_deriv (by ring)

end Laughlin.Pole
