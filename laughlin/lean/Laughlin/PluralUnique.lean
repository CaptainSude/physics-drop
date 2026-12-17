import Laughlin.PluralGround

/-! # Uniqueness in the charge sector, with arbitrary coincidences -/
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

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem charge {x : Space q} (h : x ∈ sector _ n) (a : ℂ) : a • x ∈ sector _ n := by
  rw [mem_sector] at *
  rw [map_smul,h,smul_comm]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem neutral {x : Space (q+1)} {A : Fin m → Pair} (h : x ∈ zero A q)
    (a : ℂ) : a • x ∈ zero A q := by
  constructor
  · apply (mem_Z _).mpr
    intro b hb
    rw [map_smul,(mem_Z x).mp h.1 b hb,smul_zero]
  intro u hu
  rw [map_smul,h.2 _ hu,smul_zero]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem nonvanishing {x : Space (q+1)} (h : chart _ n x = wave p) : x ≠ 0 := by
  obtain ⟨y,hy⟩ := Chart.exists_regular (n := n) p
  intro hz
  apply wave_ne hy
  rw [← h,hz,map_zero,Pi.zero_apply]

include o D₀ in
theorem unique (he : k+2 = flux n m) (hw : w ∈ sector _ n)
    (hp : chart _ n w = wave p) (hv : v ∈ sector _ n)
    (hz : v ∈ zero (sites p) (k+2)) :
    ∃ c : ℂ, v = c • w := by
  obtain ⟨c,hc,_⟩ := Chart.ground_line (admissible o D₀ he hz)
  refine ⟨c,injective o D₀ hv (charge hw c) ?_⟩
  funext y
  rw [chart_scale,hp,hc]

end Laughlin.Occupied.Cut
