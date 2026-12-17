import Laughlin.ArcTrack

/-!
# The planar return amplitude

Two ordinary pins turn through a positive half circle in the plane.
The phase of the smooth magnetic term is removed analytically.
-/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open Braid
variable {C : ChartSpace D s E} {a : ℝ}

structure Run (D : Core n) (s T : ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  chart : ChartSpace D s E
  rotation : Rotation chart
  u : ℝ → E
  solution : Drive.Solution rotation.H chart.point u T

attribute [local instance] Run.normed Run.innerE Run.complete

namespace Run
variable {T : ℝ} (R : Run D s T)

def amplitude := inner ℂ (R.u 0) (R.u 1)

theorem initial : R.u 0 = ‖R.chart.root‖⁻¹ • R.chart.root := by
  rw [R.solution.init,ChartSpace.point,R.chart.at_zero]

theorem fidelity (h : Visible P D) :
    ‖R.amplitude-offset s 1‖ ≤ ‖R.u 1 - R.chart.point 1‖ := by
  have he : inner ℂ (R.u 0) (R.chart.point 1) = offset s 1 := by
    rw [R.solution.init,R.chart.arrive,inner_smul_right,inner_self_eq_norm_sq_to_K,
      R.rotation.unit h]
    simp
  rw [amplitude,← he,← inner_sub_right]
  apply (norm_inner_le_norm ..).trans
  rw [R.solution.init,R.rotation.unit h,one_mul]

end Run

def Protocol (P : Pool) (s : ℝ) (T : ℕ → ℝ) (x : ℕ → ℂ) :=
  ∀ᶠ n in atTop, ∃ D : Core n, Visible P D ∧ ∃ R : Run D s (T n), x n = R.amplitude

namespace Protocol
variable {T : ℕ → ℝ} {x : ℕ → ℂ}
  (H : Protocol P s T x) (hs : 0 < s) (clock : Tendsto T atTop atTop)
include H hs clock

/-- The initial state is the normalized prescribed polynomial.
The speed of growth of the duration is arbitrary. -/
theorem amplitude : Tendsto x atTop (𝓝 (offset s 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,m,hm,hw⟩ := Drive.choose_window clock (pinSpeed s)
    (acceleration P.L s) (π*charge P.L s) he
  filter_upwards [H,hw,estimates P hs (div_pos hδ Real.pi_pos),P.bounds.plane.bound]
    with n hn hT hf hc
  obtain ⟨D,hD,R,hx⟩ := hn
  have h := R.rotation.track hD hs hδ hc (hf hD R.chart)
  have ht := (Drive.accuracy h R.solution hm).trans_lt hT
  rw [dist_eq_norm,hx]
  exact (R.fidelity hD).trans_lt (lt_of_pow_lt_pow_left₀ 2 he.le ht)

theorem exchange :
    Tendsto (fun n ↦ phase (π*(s/2)) * x n) atTop (𝓝 (phase (π*alpha s))) := by
  have he : phase (π*(s/2)) * offset s 1 = phase (π*alpha s) := by
    rw [offset,← phase_add,alpha]
    congr 1; ring
  rw [← he]
  exact (H.amplitude hs clock).const_mul _

end Protocol
end Laughlin.Droplet
