import Laughlin.PaceLab

/-! # The observed amplitude at arbitrary smooth speed -/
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

theorem produces : records (n+2) (z ∘ f) T
    ((travel D o h g H track p).observation ht) := by
  let A := travel D o h g H track p
  let U := A.evolution ht
  rw [independence (travel_initial D o h g H track p)]
  refine ⟨U.u,U.init,fun t hs ↦ ?_,?_⟩
  · rw [← travel_eq D o h g H track p]
    exact U.schrodinger t hs
  exact Lab.overlap _ _

include H track p ht in
theorem unique_timed : ∃! a, records (n+2) (z ∘ f) T a := by
  let A := travel D o h g H track p
  refine ⟨_,produces D o h g H track p ht,?_⟩
  intro a ha
  rw [independence (travel_initial D o h g H track p)] at ha
  obtain ⟨u,hu,hd,ha⟩ := ha
  let U : A.Evolution T := ⟨ht,u,hu,fun t hs ↦ by
    change HasDerivAt u (-(T • (travel D o h g H track p).J ((travel D o h g H track p).H t (u t)))) t
    rw [travel_eq]
    exact hd t hs⟩
  have he : u 1 = (A.evolution ht).u 1 :=
    A.solution_unique U (A.evolution ht) ⟨zero_le_one,le_rfl⟩
  rw [ha,he]
  exact (Lab.overlap _ _).symm

theorem read_timed :
    amplitude (n+2) (z ∘ f) T = (travel D o h g H track p).observation ht :=
  value (unique_timed D o h g H track p ht) (produces D o h g H track p ht)

end Laughlin.Occupied.Lab
