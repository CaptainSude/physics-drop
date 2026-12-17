import Laughlin.LabCompare
import Laughlin.PaceComparison

/-! # Initial conditions at arbitrary points of the actual path -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config 2} {r b T : ℝ} {a c : ℂ}
open Transport Transport.Assembly Finset
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  (D : Sphere.Regular B) (o : X)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
open Braid
variable {K : ℝ} (h : 2 ≤ flux (n+2) 2) (g : Gap (flux (n+2) 2))
  (H : Orbital.Single (sample D o (n+2) 2 h g).T K)
open Dynamics
variable (track : Track r b z v) {f l : ℝ → ℝ} (p : Timing f) (ht : 0 < T)

def travel : Motion (States (n+2)) :=
  let U := sample D o (n+2) 2 h g
  (U.medium.motion U.occupied H track).timed p

theorem travel_initial :
    Initial (n+2) ((z ∘ f) 0) ((travel D o h g H track p).w 0) := by
  let U := sample D o (n+2) 2 h g
  let A := U.medium.motion U.occupied H track
  let w := A.w (f 0)
  have hc : w ∈ U.V := U.medium.mem U.occupied z (f 0)
  have hz : U.medium.H (z (f 0)) w = 0 := A.ground (f 0)
  have hn : ‖w‖ = 1 := A.unit (f 0)
  change Initial (n+2) (z (f 0)) w
  refine ⟨hn,hc,?_,?_⟩
  · rw [← H_eq D o _ h g]
    exact hz
  intro u hu he
  rw [← H_eq D o _ h g] at he
  obtain ⟨a,b,ha⟩ := U.medium.span (z (f 0)) H (track.distinct (f 0)) hc hz hn (u := u) hu he
  refine ⟨⟨a,b⟩,?_⟩
  rw [scalar]
  exact ha

theorem travel_eq (t : ℝ) (w) : - (T • (travel D o h g H track p).J
    ((travel D o h g H track p).H t w)) =
    (-Complex.I * T) • hamiltonian (flux (n+2) 2) ((z ∘ f) t) w := by
  rw [← H_eq D o _ h g,← generator]
  rfl

end Laughlin.Occupied.Lab
