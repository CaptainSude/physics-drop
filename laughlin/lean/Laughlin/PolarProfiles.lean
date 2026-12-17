import Laughlin.PolarSupply
import Laughlin.LinkGap
import Laughlin.BallSphere
import Laughlin.FlatWinding

/-! # Common limiting profiles and the three ordered overshoots -/
noncomputable section
namespace Laughlin.Statistics
open Occupied Occupied.Globe Rim Chart Chart.Group MeasureTheory Filter Sphere
open scoped Topology
variable {Θ : Type} [MeasurableSpace Θ]
  {ν : Measure Θ} [IsProbabilityMeasure ν] (R : Angle ν)

theorem profiles :
    Lifted 1 (Guest.profile (round.axes R) 3 1 pole) (curve 1 false) ∧
    ProfileLimit (flatProfile 1) (curve 1 false) ∧
    Lifted 3 (Guest.profile (round.axes R) 3 3 pole) (curve 0 true) ∧
    ProfileLimit (flatProfile 3) (curve 0 true) := by
  have D := round.regular R
  have Q := Polar.meridian R
  have L := (Polar.supply D Source.bulk Q (le_refl 1)).common_one D pole
  exact ⟨L.1,L.2,(Polar.supply D Source.bulk Q zero_le_one).common_three D pole⟩

theorem overscreening :
    Overshoots 1 (curve 1 false) ∧ Overshoots 3 (curve 0 true) := by
  obtain ⟨Θ,m,ν,hν,⟨R⟩⟩ := Sphere.turn
  obtain ⟨p,_,q,_⟩ := profiles R
  exact ⟨by simpa using p.strict, by simpa using q.strict⟩

theorem plane_windings : FlatWinding 1 (curve 1 false) ∧ FlatWinding 3 (curve 0 true) := by
  obtain ⟨Θ,m,ν,hν,⟨R⟩⟩ := Sphere.turn
  obtain ⟨p,hp,q,hq⟩ := profiles R
  exact ⟨.of_limit hp p.pos,.of_limit hq q.pos⟩

end Laughlin.Statistics
