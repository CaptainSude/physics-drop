import Laughlin.LinkGap
import Laughlin.DualFamily
import Laughlin.PolarProfiles
import Laughlin.StillSupply
import Laughlin.Crossover

/-!
# The exchange function between contact and one third

Both finite-volume limits and all Taylor and tail assertions in
`Split.Crossover` require just the unpinned squared-operator inequality.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Occupied.Globe Rim Chart Chart.Group MeasureTheory Filter Sphere
open scoped Topology
variable {Θ : Type} [MeasurableSpace Θ]
  {ν : Measure Θ} [IsProbabilityMeasure ν] (R : Angle ν)

theorem comparison : Split.Family := by
  obtain ⟨Θ,m,ν,hν,⟨R⟩⟩ := Sphere.turn
  exact Polar.family pole (round.regular R) Source.bulk

theorem crossover : Split.Crossover := by
  obtain ⟨Θ,m,ν,hν,⟨R⟩⟩ := Sphere.turn
  have D := round.regular R
  exact comparison.crossover D (systems D Source.bulk 2)

end Laughlin.Statistics
