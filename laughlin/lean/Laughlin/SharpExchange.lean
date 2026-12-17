import Laughlin.Statistics
import Laughlin.Onset

/-! # Exponential accuracy of matched return amplitudes -/
noncomputable section
open Filter Real
open scoped Topology
namespace Laughlin
open Transport Dynamics Braid
attribute [local instance] Run.normed Run.inner Run.finite

theorem growing_radius : Tendsto (fun n : ℕ ↦ √(n:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun a ↦ ?_
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (a^2))] with n h
  exact (le_abs_self a).trans ((sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt h))

def exponentRate (K a : ℝ) := Transport.exponent K a 2/2
def expCost (K a A : ℝ) := A^26 * residual K a 2 52

theorem rate_pos {K a : ℝ} (hk : 1 ≤ K) (ha : 0 < a) : 0 < exponentRate K a :=
  half_pos (exponent_positive hk ha 2)

/-- The only scales used in the estimate. The separation of all
remote probes is at least a√n. The common bare geometric bound is An. -/
def matched (r R : ℝ) {K : ℝ} (hk : 1 ≤ K) (a A : ℝ)
    (T : ℕ → ℝ) (x y : ℕ → ℂ) :=
  ∀ᶠ n : ℕ in atTop, active K a 2 √n →
    ∃ (e : Run n (scale hk a A 2 √n) (exchange r) (exchangeV r) K (A*√n) (A*n) (T n))
      (c : Run n (scale hk a A 2 √n) (control r R) (controlV r) K (A*√n) (A*n) (T n)),
      x n = e.amplitude ∧ y n = c.amplitude

variable {r R K a A : ℝ} {T : ℕ → ℝ} {x y : ℕ → ℂ}
  (hr : 0 < r) (hR : r < R) (hk : 1 ≤ K) (ha : 0 < a) (hA : 8 ≤ A)
  (runs : matched r R hk a A T x y)
  (clock : Tendsto (fun n : ℕ ↦ (n:ℝ)/T n) atTop (𝓝 0))

include hr hR hk ha hA runs clock
theorem exponential_exchange :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ ‖y n‖ ∧
      ‖x n / y n - phase (π/3)‖ ≤
      4 * timeCost (cost K 2) A * ((n:ℝ)/T n) +
      2 * expCost K a A * exp (-exponentRate K a*√n) := by
  have ht : Tendsto (fun n : ℕ ↦ timeCost (cost K 2) A * ((n:ℝ)/T n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := timeCost (cost K 2) A)).mul clock
  have he := (exp_fall (rate_pos hk ha) (expCost K a A)).comp growing_radius
  filter_upwards [runs,growing_radius.eventually (activation hk ha 2),
    growing_radius.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
    ht.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    he.eventually_le_const (by norm_num : (0:ℝ)<1/16)] with n run h hn hn' hs hf
  obtain ⟨e,c,hx,hy⟩ := run h
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have htime := error_on_paths (D := cost K 2) (by linarith only [hA] : 0 ≤ A) hN e.S.pos
  have hloss : (scale hk a A 2 √n).e 26 ≤ expCost K a A * exp (-exponentRate K a*√n) :=
    cost_bound hk ha hA hn 2 26
  have hsmall := ((scale hk a A 2 √n).mono (by decide : 9 ≤ 26)).trans (hloss.trans hf)
  obtain ⟨hc,hh⟩ := exchange_estimate hr hR e c hsmall (htime.trans hs)
  rw [hx,hy]
  exact ⟨hc,hh.trans (by linarith only [htime,hloss])⟩

theorem exchange_limit :
    Tendsto (fun n ↦ x n / y n) atTop (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  have ht := (tendsto_const_nhds (x := 4 * timeCost (cost K 2) A)).mul clock
  have he := (exp_fall (rate_pos hk ha) (2 * expCost K a A)).comp growing_radius
  have h := ht.add he
  simp only [mul_zero,zero_add] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((exponential_exchange hr hR hk ha hA runs clock).mono fun _ hh ↦ hh.2) h

end Laughlin
