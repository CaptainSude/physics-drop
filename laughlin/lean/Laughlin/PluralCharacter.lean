import Laughlin.PluralUnique

/-! # The explicit polynomial characterization in both directions -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart
variable {p : Config m} {P : Columns (q+1)}
variable {B} (D₀ : Regular B)
  {w : Space (k+2+1)} {v : Space (k+2+1)}
open Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

include o D₀ in
theorem iff_chart (he : k+2 = flux n m) (hw : w ∈ sector _ n) :
    w ∈ zero (sites p) (k+2) ↔ Admissible p (chart _ n w) := by
  refine ⟨admissible o D₀ he,fun ha ↦ ?_⟩
  obtain ⟨u,hu,hp⟩ := wave_exists o D₀ he p
  obtain ⟨c,hc,_⟩ := Chart.ground_line ha
  have hx : w = c • u := by
    apply injective o D₀ hw (charge hu c)
    funext y
    rw [chart_scale,hp,hc]
  exact hx ▸ neutral (of_wave o D₀ he hu (congrFun hp)) c

include o D₀ in
theorem scaled_iff (he : k+2 = flux n m) (hw : w ∈ sector _ n)
    {a : ℝ} (ha : a ≠ 0) :
    w ∈ zero (sites p) (k+2) ↔ Admissible p ((a • chart _ n) w) := by
  rw [LinearMap.smul_apply,← map_smul,← iff_chart o D₀ he ((sector _ _).smul_mem _ hw)]
  refine ⟨(zero _ _).smul_mem a,fun h ↦ ?_⟩
  simpa only [inv_smul_smul₀ ha] using (zero _ _).smul_mem a⁻¹ h

end Laughlin.Occupied.Cut
