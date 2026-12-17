import Laughlin.LinkGap
import Laughlin.StillSupply
import Laughlin.FractionalStatistics
import Laughlin.CotangentLaw
import Laughlin.PairEstimate

/-!
# One third of an electron missing in each cap

Both the plasma law and the measurement area are specified by finite
integrals. The same bound holds simultaneously at all admissible radii.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Occupied.Globe Transport MeasureTheory Tracer Tracer.Plasma Filter Real
open scoped Topology
variable {m : ℕ}

theorem screening (m : ℕ) [NeZero m] :
    ∃ U c C : ℝ, 0 < U ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r, U ≤ r → 100*r ≤ √N → ∀ A : Fin m → Point, Apart (distance Globe.chord N) (100*r) A →
      (∀ x, (∀ i, capRadius N r < Globe.chord (A i) x) →
        |electron law Globe.chord N A x - (1 + m/(3*(N:ℝ)))| ≤ C*exp (-c*r)) ∧
      (∀ i, |missing law Globe.chord N A i (capRadius N r) - 1/3| ≤ C*exp (-c*r)) := by
  obtain ⟨Θ,mΘ,ν,hν,R,B,D⟩ := realize
  obtain ⟨U,c,C,hu,hc,hC,he⟩ := (systems D Source.bulk m).screening
  refine ⟨U,c,C,hu,hc,hC,?_⟩
  filter_upwards [he] with N hN
  intro r hr hr' A hA
  exact ⟨(hN r hr hr' A hA).bulk,(hN r hr hr' A hA).charge⟩

theorem pairs (m : ℕ) :
    ∃ c C U : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ U ∧
    ∀ᶠ n : ℕ in atTop, ∀ u ≥ U, ∀ A : Fin m → Point,
      Apart (fun x y ↦ √(n+2:ℕ)*Globe.chord x y) u A → ∀ x y, u ≤ √(n+2:ℕ)*Globe.chord y x →
      |second law Globe.chord A n x y - rho law Globe.chord A (n+1) x * rho law Globe.chord A (n+1) y| ≤
        C * exp (-c*u) := by
  obtain ⟨Θ,mΘ,ν,hν,R,B,D⟩ := realize
  exact (systems D Source.bulk m).pairs

end Laughlin.Statistics
