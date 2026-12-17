import Laughlin.LinkGap
import Laughlin.MagnetProtocol

/-!
# Exchange at fixed magnetic separation for arbitrarily slow divergence of time

The experiment is specified by the same finite matrix and initial conditions
as in the macroscopic theorem. The phase is the value on the crossover curve.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied MeasureTheory Filter Real
open scoped Topology
variable {s : ℝ} {T : ℕ → ℝ}
  (hs : 0 < s) (clock : Tendsto T atTop atTop)
include hs

theorem magnetic_measured :
    ∀ᶠ N in atTop, ∀ t : ℝ, 0 < t →
    (∃! a, Lab.records N (Braid.exchange (Split.radius N s)) t a) ∧
    (∃! a, Lab.records N (Braid.control (Split.radius N s) 1) t a) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  exact Magnet.measured D Globe.pole Source.bulk hs

include clock

theorem magnetic_accuracy :
    ∃ C c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ᶠ N in atTop,
      1/2 ≤ ‖Lab.control (Split.radius N s) 1 T N‖ ∧
      ‖Lab.exchange (Split.radius N s) T N / Lab.control (Split.radius N s) 1 T N -
        Braid.phase (π*Split.roundAngle N s)‖ ≤
          4*(C/T N) + 2*(π*(b*exp (-c*√N))) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  obtain ⟨a,Y⟩ := Magnet.protocol D Globe.pole Source.bulk hs clock
  exact ⟨Microscopic.cost Transport.Orbital.Vacancy.constant a s,Y.accuracy hs clock
    (systems D Source.bulk 2) ⟨Globe.pole,Transport.Orbital.orientation D Globe.pole⟩⟩

theorem magnetic :
    (∀ᶠ N in atTop, 1/2 ≤ ‖Lab.control (Split.radius N s) 1 T N‖) ∧
    Tendsto (fun N ↦ Lab.exchange (Split.radius N s) T N /
      Lab.control (Split.radius N s) 1 T N) atTop (𝓝 (Braid.phase (π*Split.alpha s))) := by
  obtain ⟨Θ,m,ν,hν,A,B,D⟩ := Globe.realize
  obtain ⟨a,Y⟩ := Magnet.protocol D Globe.pole Source.bulk hs clock
  exact Y.exchange hs clock (systems D Source.bulk 2)
    ⟨Globe.pole,Transport.Orbital.orientation D Globe.pole⟩ comparison

end Laughlin.Statistics
