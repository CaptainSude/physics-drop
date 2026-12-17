import Laughlin.Protocol

/-!
# Fractional statistics at filling 1/3

Fix a pair of paths in angular coordinates and let n and the duration T grow.
A finite number of powers in the rapid locality estimates suffices. The
constants 26 and 27 are convenient choices, not sharp exponents.
-/

noncomputable section
open Filter Real
open scoped Topology
namespace Laughlin
open Dynamics Braid
attribute [local instance] Run.normed Run.inner Run.finite

def timeCost (D A : ℝ) := 4*D^2*A + 14*D^3*A^2

theorem error_on_paths {D A N T : ℝ} (hA : 0 ≤ A) (hN : 1 ≤ N) (hT : 0 < T) :
    adiabaticError D (A * √N) (A*N) T ≤ timeCost D A * (N/T) := by
  have hN' : 0 ≤ N := zero_le_one.trans hN
  have h := Real.sq_sqrt hN'
  have hroot : √N ≤ N := le_of_sq_le_sq (by nlinarith only [h, hN]) hN'
  unfold adiabaticError timeCost
  rw [← mul_div_assoc, mul_pow A, h]
  apply div_le_div_of_nonneg_right _ hT.le
  linarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ D^2*A by positivity)]

theorem finite_loss {s : Scale} {N A C : ℝ} (hN : 0 < N)
    (hb : s.B ≤ A * N) (hδ : s.δ ≤ C / N^27) :
    s.e 26 ≤ A^26 * C * N⁻¹ := by
  calc
    _ ≤ (A*N)^26 * (C/N^27) :=
      mul_le_mul (pow_le_pow_left₀ s.pos.le hb 26) hδ s.nonneg (by positivity)
    _ = _ := by field_simp

/-- A sequence of experiments. The data can be supplied only for sufficiently
large n. The speed bound is O(√n), acceleration bound O(n), and the bare
geometric constants at most linear in n. C controls the remote filter tail
with six distance powers already reserved. -/
def Experiments (r R K A C : ℝ) (T : ℕ → ℝ) (x y : ℕ → ℂ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ (s : Scale)
    (e : Run n s (exchange r) (exchangeV r) K (A * √n) (A*n) (T n))
    (c : Run n s (control r R) (controlV r) K (A * √n) (A*n) (T n)),
    x n = e.amplitude ∧ y n = c.amplitude ∧ s.B ≤ A*n ∧ s.δ ≤ C / (n:ℝ)^27

/-- The quantitative comparison and the nonvanishing needed to form a
quotient. The exact finite estimate with arbitrary filter errors is
exchange_estimate. -/
theorem exchange_rate {r R K A C : ℝ} {T : ℕ → ℝ} {x y : ℕ → ℂ}
    (hr : 0 < r) (hR : r < R) (hA : 0 ≤ A)
    (runs : Experiments r R K A C T x y)
    (clock : Tendsto (fun n : ℕ ↦ (n:ℝ) / T n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ ‖y n‖ ∧
      ‖x n / y n - phase (π/3)‖ ≤
      4 * timeCost (cost K 2) A * ((n:ℝ) / T n) + 2 * A^26 * C * (n:ℝ)⁻¹ := by
  have ht : Tendsto (fun n : ℕ ↦ timeCost (cost K 2) A * ((n:ℝ)/T n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := timeCost (cost K 2) A)).mul clock
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n : ℕ ↦ A^26*C*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := A^26*C)).mul hn
  filter_upwards [runs, eventually_ge_atTop 1, ht.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    hf.eventually_le_const (by norm_num : (0:ℝ)<1/16)] with n run hn' hs he
  obtain ⟨s, e, c, hx, hy, hb, hδ⟩ := run
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have htime := error_on_paths (D := cost K 2) hA hN e.S.pos
  have hloss := finite_loss (zero_lt_one.trans_le hN) hb hδ
  have hsmall := (s.mono (by decide : 9 ≤ 26)).trans (hloss.trans he)
  obtain ⟨hc, hh⟩ := exchange_estimate hr hR e c hsmall (htime.trans hs)
  rw [hx, hy]
  exact ⟨hc, hh.trans (by linarith only [htime, hloss])⟩

/-- The operational statistical phase, as a simultaneous large-system and
slow-motion limit. The conclusion concerns complex return amplitudes. -/
theorem fractional_statistics {r R K A C : ℝ} {T : ℕ → ℝ} {x y : ℕ → ℂ}
    (hr : 0 < r) (hR : r < R) (hA : 0 ≤ A)
    (runs : Experiments r R K A C T x y)
    (clock : Tendsto (fun n : ℕ ↦ (n:ℝ) / T n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ x n / y n) atTop (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := 4 * timeCost (cost K 2) A)).mul clock).add
    ((tendsto_const_nhds (x := 2 * A^26 * C)).mul hn)
  simp only [mul_zero, add_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((exchange_rate hr hR hA runs clock).mono fun _ hh ↦ hh.2) h

end Laughlin
