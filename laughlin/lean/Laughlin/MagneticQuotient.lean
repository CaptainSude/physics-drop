import Laughlin.MagneticExperiment

/-! # Quantitative comparison of the two complex amplitudes -/
noncomputable section
namespace Laughlin.Microscopic
open Real Chart Transport Filter MeasureTheory Sphere Dynamics Spin Braid Set
open scoped Topology RealInnerProductSpace
variable {n : ℕ} {s K R T t ε ℓ : ℝ} {p v : ℝ → Config 2}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {r : Angle ν}
  {B : Axes μ d r} {C : Affine μ d} {z : Config 2}
open Split
attribute [local instance] Trial.normed Trial.inner Trial.finite
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable (O : Pointed B C)
  (e : Trial C n (exchange (radius n s)) K R T)
  (c : Trial C n (Braid.control (radius n s) 1) K R T)
  (hs : 0 < s) (hn : 2 ≤ n) (hr : radius n s ≤ 1/3) (slow : cost K R s / T ≤ 1/2)

include O hs in
theorem matching :
    Braid.phase (rotation e.S (exchange (radius n s))) /
      Braid.phase (rotation c.S (Braid.control (radius n s) 1)) =
      Braid.phase (π * c.reading.value s 1) := by
  have he : rotation e.S (exchange (radius n s)) = rotation c.S (exchange (radius n s)) := by
    apply (div_left_inj' pi_ne_zero).mp
    apply add_right_cancel (b := smoothTerm n (radius n s))
    rw [angle_round O e.norm (Chart.Motion_skew _) hs.le,
      angle_round O c.norm (Chart.Motion_skew _) hs.le]
  rw [← phase_sub,he]
  congr 1
  change _ = π * ((rotation c.S (exchange (radius n s)) -
    rotation c.S (Braid.control (radius n s) 1))/π)
  rw [mul_div_cancel₀ _ pi_ne_zero]

include O hs hn hr slow in
theorem quotient :
    1/2 ≤ ‖c.amplitude‖ ∧
    ‖e.amplitude / c.amplitude - Braid.phase (π * c.reading.value s 1)‖ ≤ 4 * (cost K R s / T) := by
  have hp : 1 ≤ n := by omega
  have he := e.estimate hn hs hr (exchange_track (radius_pos hp hs) (by linarith : radius n s < 1))
    (exchange_tight hp hs) B.area
  have hc := c.estimate hn hs hr (control_track (radius_pos hp hs) (by linarith))
    (control_tight hp hs) B.area
  rw [← matching O e c hs]
  exact Braid.quotient he hc (Braid.phase_norm _) (Braid.phase_norm _) slow

include O hs hn hr slow in
theorem track_estimate {δ : ℝ} (h : |c.reading.value s 1 - roundAngle n s| ≤ δ) :
    1/2 ≤ ‖c.amplitude‖ ∧ ‖e.amplitude / c.amplitude - Braid.phase (π * roundAngle n s)‖ ≤
      4 * (cost K R s / T) + 2*(π*δ) := by
  obtain ⟨hy,he⟩ := quotient O e c hs hn hr slow
  refine ⟨hy,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ?_)⟩
  apply (phase_lipschitz ..).trans
  rw [← mul_sub,abs_mul,abs_of_pos pi_pos]
  gcongr

end Laughlin.Microscopic
