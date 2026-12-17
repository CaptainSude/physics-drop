import Laughlin.RatioMean
import Mathlib.Analysis.Complex.Circle

/-! # A concrete angular variable for circle averages -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory

theorem turn : ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : Measure Θ),
    IsProbabilityMeasure ν ∧ Nonempty (Angle ν) := by
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  let ν := (Measure.haarMeasure ⊤ : Measure Circle)
  have hp : IsProbabilityMeasure ν := by
    constructor
    exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))
  refine ⟨Circle,inferInstance,ν,hp,⟨⟨fun t ↦ (t:ℂ),?_,Circle.norm_coe,?_⟩⟩⟩
  · exact (show Continuous (fun t : Circle ↦ (t:ℂ)) from continuous_subtype_val).measurable
  intro z hz
  let u : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  exact ⟨MeasurableEquiv.mulLeft u,measurePreserving_mul_left ν u,fun _ ↦ rfl⟩

end Laughlin.Sphere

