import Laughlin.MicroscopicLimit
import Laughlin.MagneticStatistics
import Laughlin.LabReading

/-! # From the ordinary ground condition to a magnetic sector -/
noncomputable section
namespace Laughlin.Occupied.Magnet
open Chart MeasureTheory Filter Real Transport Transport.Assembly Braid Finset
open scoped Topology RealInnerProductSpace
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  {N n : ℕ} {z v : ℝ → Config 2} {p : Config 2} {r b T K a t : ℝ}

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {A : Dynamics.Motion E} {o : X}

omit [IsProbabilityMeasure ν] in
theorem sector_zero (M : Medium α B o A.V A.J (n+2) 2) (H : Orbital.Single M.T K)
    (hv : A.V ≠ ⊥) (e : A.H t = M.H p) :
    Microscopic.vanishes (A := A) (M.basis hv) p t := by
  intro u hu
  rw [e,M.zero H] at hu
  have hz := Stage.zeros (A := A) M H p u u.property hu hv
  have he : Assembly.read (M.basis hv) 1 u = fun x ↦ (M.basis hv).read x u := by
    funext x
    rw [read_mem,one_mul]
  rwa [he] at hz

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem different (C : Affine μ d) (G : Tracer.SphereArea μ d)
    (track : Track r b z v) (t : ℝ) : Cut.Different d (C.point ∘ z t) :=
  fun i j hij ↦ (clearance_pos track.radius track.outside).trans_le (track.apart_sphere C G t i j hij)

end Laughlin.Occupied.Magnet
