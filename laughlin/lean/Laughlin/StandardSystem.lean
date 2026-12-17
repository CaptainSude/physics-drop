import Laughlin.StandardSample

/-! # A single round geometry and the asymptotic unpinned Fock inequality -/
noncomputable section
namespace Laughlin.Occupied
open Transport Transport.Orbital Chart MeasureTheory Sphere Filter Real
open scoped Topology
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {N m q : ℕ} (D : Regular B) (o : X)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
open Transport.Assembly

/-- The external bound is imposed on the explicit annihilation rows for all
sufficiently large fluxes. Both adjacent fluxes follow from this one input. -/
def BulkGap := ∀ᶠ q : ℕ in atTop, Gap q

namespace BulkGap
variable (g : BulkGap)

def threshold : ℕ := (eventually_atTop.mp g).choose

theorem at_flux {q : ℕ} (h : g.threshold ≤ q) : Gap q := (eventually_atTop.mp g).choose_spec q h

theorem high (h : g.threshold + 2 ≤ N) (m : ℕ) : 2 ≤ flux N m := by unfold flux; omega

theorem present (h : g.threshold + 2 ≤ N) (m : ℕ) : Gap (flux N m) :=
  g.at_flux (by unfold flux; omega)

theorem preceding (h : g.threshold + 2 ≤ N) (m : ℕ) : Gap (flux N m - 1) :=
  g.at_flux (by unfold flux; omega)

def standard (m : ℕ) : Adjacent m where
  start := g.threshold+2
  system N h := sample D o N m (g.high h m) (g.present h m)
  rows N h := ⟨adapted D o N m (g.high h m) (g.present h m) (g.preceding h m)⟩

end BulkGap
end Laughlin.Occupied
