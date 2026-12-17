import Laughlin.FockSupport

/-! # From vanishing almost everywhere to vanishing at every point -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open Chart
variable {C : Affine μ d} {u v : Pair}
open Filter Tracer
open scoped Topology

theorem by_continuity (G : SphereArea μ d) (C : Affine μ d)
    {Y : Type*} [Zero Y] [TopologicalSpace Y] [T1Space Y] (f : ℂ → Y)
    (hf : Continuous f) (h : ∀ᵐ x ∂μ, f (C.coord x) = 0) (z : ℂ) : f z = 0 := by
  by_contra he
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (hf.continuousAt.eventually_ne he)
  obtain ⟨r,hr,hu,hg⟩ := local_radius G C z hε
  have hz : ∀ᵐ x ∂μ, ¬d (C.point z) x ≤ r := by
    filter_upwards [C.ae,h] with x hx hy
    intro ht
    exact hh (hg (C.coord x) (by rwa [hx])) hy
  have hn : μ {x | d (C.point z) x ≤ r} = 0 := by simpa only [not_not] using ae_iff.mp hz
  have hp := G.cap (C.point z) r hr hu
  rw [measureReal_def,hn,ENNReal.toReal_zero] at hp
  exact (pow_pos hr 2).ne hp

end Laughlin.Transport.Orbital
