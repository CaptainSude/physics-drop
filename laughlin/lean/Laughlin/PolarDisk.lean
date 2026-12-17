import Laughlin.PolarLatitude

/-! # Rotation-invariant orbital probability measure with the exact binomial moments -/
noncomputable section
namespace Laughlin.Rim
open MeasureTheory Sphere Real Finset
open scoped ENNReal ComplexConjugate
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} (R : Angle ν)
  {n m q k j : ℕ}

def radialDraw (R : Angle ν) (p : ℝ × Θ) := (radiusAt p.1:ℂ) * R.p p.2

theorem radialDraw_meas : Measurable (radialDraw R) := by
  unfold radialDraw radiusAt
  exact Measurable.mul (by fun_prop) (R.meas.comp measurable_snd)

def orbitalMeasure (R : Angle ν) (q : ℕ) : Measure ℂ :=
  ((latitude q).prod ν).map (radialDraw R)

variable [IsProbabilityMeasure ν]

instance orbital_probability : IsProbabilityMeasure (orbitalMeasure R q) :=
  Measure.isProbabilityMeasure_map (radialDraw_meas R).aemeasurable

theorem measured_moment (hj : j ≤ q) :
    (∫ z, ‖z‖^(2*j) ∂orbitalMeasure R q) = sphere q j := by
  have he (p : ℝ × Θ) : ‖radialDraw R p‖ = radiusAt p.1 := by
    simp [radialDraw,R.unit,radiusAt]
  rw [orbitalMeasure,integral_map (radialDraw_meas R).aemeasurable (by fun_prop)]
  simp_rw [he]
  have hp : MeasurePreserving Prod.fst ((latitude q).prod ν) (latitude q) :=
    measurePreserving_fst
  rw [← latitude_moment hj]
  exact (integral_map hp.measurable.aemeasurable
    ((show Measurable (fun t ↦ radiusAt t ^ (2*j)) by unfold radiusAt; fun_prop).aestronglyMeasurable)).symm.trans
      (by rw [hp.map_eq])

theorem orbital_moments (q : ℕ) : Moments (orbitalMeasure R q) q where
  finite j hj := by
    by_contra h
    have hp : 0 < sphere q j := inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hj))
    exact hp.ne ((integral_undef h).symm.trans (measured_moment R hj))
  moment j hj := measured_moment R hj

theorem orbital_radial (q : ℕ) : Radial (orbitalMeasure R q) := by
  intro t ht
  obtain ⟨e,he,h⟩ := R.spin t ht
  have hu := Measure.map_prod_map (latitude q) ν measurable_id he.measurable
  rw [Measure.map_id,he.map_eq] at hu
  have hf : (fun z ↦ t*z) ∘ radialDraw R = radialDraw R ∘ (Prod.map id e) := by
    funext x
    simp [radialDraw,h,mul_left_comm t]
  rw [orbitalMeasure,Measure.map_map (by fun_prop) (radialDraw_meas R),hf,
    ← Measure.map_map (radialDraw_meas R) (measurable_id.prodMap he.measurable),← hu]

end Laughlin.Rim
