import Laughlin.PolarIdeal

/-! # The compressed kernel has every required zero, with multiplicity -/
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
variable [IsProbabilityMeasure μ]

include o D₀ in
theorem admissible (he : k+2 = flux n m) (hw : w ∈ zero (sites p) (k+2)) :
    Chart.Admissible p (chart _ n w) := by
  have e : Extra p (k+2) (chart _ n w) :=
    Polar.extra o D₀ (by unfold flux at he; omega) hw
  intro x i
  obtain ⟨T,hd,hx,hp,ht⟩ := e x i
  exact ⟨T,⟨hd.trans_eq he,hx,hp⟩,ht⟩

end Laughlin.Occupied.Cut
