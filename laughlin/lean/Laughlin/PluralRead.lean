import Laughlin.PluralWave

/-! # Identifying the affine readout with the spherical coherent chart -/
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
theorem affine_annihilate (k : ℕ) :
    annihilate (k+2) = (encoding B o k).col (north D₀ o) := by
  funext z
  rw [annihilate,site_val]
  rfl

theorem affine_read (w : Space (k+2+1)) (x : Config n) :
    chart _ n w x = Transport.Orbital.evaluate (encoding B o k) (north D₀ o)
      (vacuum _) w x := by
  rw [chart_apply,affine_annihilate o D₀]
  rfl

variable [IsProbabilityMeasure ν]
def oriented (B : Axes μ d R) (o : X) (k : ℕ) :
    FreeFlow (system B o k) (Diagonal.labels (system B o k).interaction) where
  free := Diagonal.source (system B o k).selfadjoint (fun _ ↦ Iff.rfl) (fun _ ↦ rfl)
  U := Diagonal.flow (system B o k).selfadjoint (fun _ ↦ Iff.rfl) (fun _ ↦ rfl)
    (Occupied.J _) J_sq iso (system B o k).imaginary
  hu := rfl

include o D₀ in
theorem detects (hw : w ∈ sector _ n) (he : ∀ x, chart _ n w x = 0) : w = 0 := by
  apply (vac B o k n).inject (oriented B o k) (exterior B o k) (north D₀ o)
    ((mem_sector _ n).mp hw)
  exact fun x ↦ (affine_read o D₀ w x).symm.trans (he x)

include o D₀ in
theorem injective (hw : w ∈ sector _ n) (hv : v ∈ sector _ n)
    (he : chart _ n w = chart _ n v) : w = v := by
  exact sub_eq_zero.mp (detects o D₀ ((sector _ _).sub_mem hw hv) fun x ↦ by
    rw [map_sub,he,sub_self,Pi.zero_apply])

end Laughlin.Occupied.Cut
