import Laughlin.PluralProjection

/-!
# The normalized Laughlin section for any effective divisor in the chart

The same charge sector works at every configuration. The spectral
projection acts by the complex inner product against the normalized
polynomial, with all repeated factors retained.
-/
noncomputable section
namespace Laughlin
open Occupied MeasureTheory Filter Chart
open scoped Topology

theorem Occupied.line_at {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
    {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
    (o : X) (D : Sphere.Regular B) {N m : ℕ}
    (h : 2 ≤ flux N m) (p : Config m) : Cut.Line N (flux N m) p := by
  have he := flux_value h
  rw [← he]
  exact Cut.ground o D he p

theorem Statistics.ground {N m : ℕ} (h : 2 ≤ flux N m) (p : Config m) :
    Cut.Line N (flux N m) p := by
  obtain ⟨Θ,mΘ,ν,hν,R,B,D⟩ := Globe.realize
  exact line_at Globe.pole D h p

end Laughlin
