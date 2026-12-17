import Laughlin.MagneticQuotient

/-! # The exchange curve in simultaneous thermodynamic and adiabatic limits -/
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

/-- The exchange and the empty control loop are run at the same speed
scale. Their durations need only tend to infinity, at any rate. -/
def Protocol (C : Affine μ d) (s K R : ℝ) (τ : ℕ → ℝ) (x y : ℕ → ℂ) :=
  ∀ᶠ n in atTop,
    ∃ (e : Trial C n (exchange (radius n s)) K R (τ n))
      (c : Trial C n (Braid.control (radius n s) 1) K R (τ n)),
      x n = e.amplitude ∧ y n = c.amplitude

namespace Protocol
variable {τ : ℕ → ℝ} {x y : ℕ → ℂ}
  (F : Protocol C s K R τ x y) (hs : 0 < s)
  (clock : Tendsto τ atTop atTop) (H : Systems B 2) (O : Pointed B C)
include F hs clock H O

theorem accuracy :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop,
      1/2 ≤ ‖y n‖ ∧ ‖x n/y n - Braid.phase (π*roundAngle n s)‖ ≤
        4*(cost K R s/τ n) + 2*(π*(b*exp (-a*√n))) := by
  obtain ⟨a,b,ha,hb,h⟩ := control_bound H O hs
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [F,h,eventually_ge_atTop 2,
    (radius_zero s).eventually_le_const (by norm_num : (0:ℝ) < 1/3),
    (clock.const_div_atTop (cost K R s)).eventually_le_const
      (by norm_num : (0:ℝ) < 1/2)] with n hn hc hl hr ht
  obtain ⟨e,c,hx,hy⟩ := hn
  rw [hx,hy]
  exact track_estimate O e c hs hl hr ht (hc c.reading)

/-- Real time evolution recovers the full limiting phase at fixed s.
The exponent is π times the real analytic function in Split.Crossover. -/
theorem exchange (G : Split.Family) :
    (∀ᶠ n in atTop, 1/2 ≤ ‖y n‖) ∧
      Tendsto (fun n ↦ x n / y n) atTop (𝓝 (Braid.phase (π*alpha s))) := by
  obtain ⟨a,b,ha,_,h⟩ := F.accuracy hs clock H O
  obtain ⟨L,P⟩ := G.estimates
  refine ⟨h.mono (fun _ hn ↦ hn.1),?_⟩
  have hh := (Guest.radial_limit ha b).comp tendsto_natCast_atTop_atTop
  have ht := ((clock.const_div_atTop (cost K R s)).const_mul 4).add
    ((hh.const_mul π).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  have he : Tendsto (fun n ↦ x n/y n - Braid.phase (π*roundAngle n s)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
    filter_upwards [h] with n hn
    rw [sub_zero]
    exact hn.2
  simpa using he.add (phase_limit (round_limit P hs.le))

end Protocol
end Laughlin.Microscopic
