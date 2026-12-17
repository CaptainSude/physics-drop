import Laughlin.LabGround

/-! # Equality of the two lab descriptions and uniqueness of the direct readout -/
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
include H

theorem record_iff (hd : Function.Injective (z 0)) :
    records (n+2) z T a ↔ (sample D o (n+2) 2 h g).record z T a := by
  rw [independence (initial D o h g H _ hd),specified]
  simp_rw [← generator,← H_eq D o _ h g,← Lab.overlap]
  rfl

theorem unique (track : Track r b z v) (ht : 0 < T) : ∃! a, records (n+2) z T a := by
  simp_rw [record_iff D o h g H (track.distinct 0)]
  exact (sample D o (n+2) 2 h g).unique H track ht

theorem reading (track : Track r b z v) (ht : 0 < T)
    (ha : (sample D o (n+2) 2 h g).record z T a) :
    amplitude (n+2) z T = a :=
  value (unique D o h g H track ht) ((record_iff D o h g H (track.distinct 0)).mpr ha)

end Laughlin.Occupied.Lab
