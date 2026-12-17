import Laughlin.LinkGap
import Laughlin.PolarExperiment

/-! # Fixed, finite magnetic radii with non-vanishing excess angle -/
noncomputable section
namespace Laughlin.Statistics
open Occupied Occupied.Globe Rim Chart Chart.Group MeasureTheory Filter Sphere
open scoped Topology
variable {Θ : Type} [MeasurableSpace Θ]
  {ν : Measure Θ} [IsProbabilityMeasure ν] (R : Angle ν)

theorem peaks :
    (∃ u v w δ, Margins 1 (Guest.profile (round.axes R) 3 1 pole) (curve 1 false) u v w δ ∧
      ∀ᶠ n in atTop, ∃ A : Polar.Experiment R n (1+3), 1+δ < axialAngle A.S w) ∧
    (∃ u v w δ, Margins 3 (Guest.profile (round.axes R) 3 3 pole) (curve 0 true) u v w δ ∧
      ∀ᶠ n in atTop, ∃ A : Polar.Experiment R n (3+3),
        3+δ < axialAngle A.S w ∧ 3+δ < exchangeAngle A.S w) := by
  have D := round.regular R
  have Q := Polar.meridian R
  constructor
  · obtain ⟨u,v,w,δ,hm,he⟩ := (Polar.supply D Source.bulk Q (le_refl 1)).winding_peak D pole
    refine ⟨u,v,w,δ,hm,?_⟩
    filter_upwards [Polar.experiments R Source.bulk (1+3),he] with n hn he
    obtain ⟨A⟩ := hn
    exact ⟨A,he A.S A.metric Polar.skew⟩
  obtain ⟨u,v,w,δ,hm,he⟩ := (Polar.supply D Source.bulk Q zero_le_one).exchange_peak D pole
  refine ⟨u,v,w,δ,hm,?_⟩
  filter_upwards [Polar.experiments R Source.bulk (3+3),he] with n hn he
  obtain ⟨A⟩ := hn
  exact ⟨A,he A.S A.metric Polar.skew⟩

end Laughlin.Statistics
