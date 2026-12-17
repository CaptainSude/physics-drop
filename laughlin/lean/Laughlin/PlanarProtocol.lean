import Laughlin.LinkGap
import Laughlin.PrintPool
import Laughlin.MagneticStatistics
import Laughlin.PlanarExchange

/-!
# The planar theorem for ordinary alternating polynomial probes

Every such family has a common spherical comparison, constructed here.
The physical run need only represent the standard planar matrix elements.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Occupied.Globe Rim Chart Chart.Group MeasureTheory Filter Sphere
open scoped Topology
variable {s : ℝ} {T : ℕ → ℝ} {x : ℕ → ℂ}

theorem planar_pool :
    ∃ P : Droplet.Pool, ∀ n, 1 ≤ n → ∀ S : Droplet.Core n,
      (∀ A ∈ S.sheets, Print.Alternating A.eval) → Droplet.Visible P S := by
  obtain ⟨Θ,m,ν,hν,⟨R⟩⟩ := Sphere.turn
  exact Print.pool pole (round.regular R) Source.bulk

theorem planar (hs : 0 < s) (clock : Tendsto T atTop atTop)
    (runs : ∀ᶠ n in atTop, ∃ S : Droplet.Core n,
      (∀ A ∈ S.sheets, Print.Alternating A.eval) ∧
      ∃ R : Droplet.Run S s (T n), x n = R.amplitude) :
    Tendsto (fun n ↦ Braid.phase (Real.pi*(s/2)) * x n) atTop
      (𝓝 (Braid.phase (Real.pi*Split.alpha s))) := by
  obtain ⟨P,hP⟩ := planar_pool
  refine Droplet.Protocol.exchange (P := P) ?_ hs clock
  filter_upwards [runs,eventually_ge_atTop 1] with n H hn
  obtain ⟨S,hS,hx⟩ := H
  exact ⟨S,hP n hn S hS,hx⟩

end Laughlin.Statistics
