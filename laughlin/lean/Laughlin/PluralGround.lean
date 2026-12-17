import Laughlin.PluralConstraints

/-! # Realization and zero energy of the wave for an arbitrary divisor -/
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
theorem of_wave (he : k+2 = flux n m) (hw : w ∈ sector _ n)
    (hp : ∀ y, chart _ n w y = wave p y) :
    w ∈ zero (sites p) (k+2) := by
  apply Polar.of_extra o D₀ (by unfold flux at he; omega) hw
  intro x i
  obtain ⟨P,⟨hd,hx,hp'⟩,ha⟩ := Chart.wave_admissible p x i
  exact ⟨P,hd.trans_eq he.symm,hx,hp',fun t ↦ (hp _).trans (ha t)⟩

include o D₀ in
theorem wave_exists (he : k+2 = flux n m) (p : Config m) :
    ∃ w : Space (k+2+1), w ∈ sector _ n ∧ chart _ n w = wave p := by
  let W := vac B o k n
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (exists_sector (show n ≤ k+2+1 by unfold flux at he; omega))
  have hi := W.create_vacuum (oriented B o k) hu hn
  obtain ⟨w,hw⟩ := W.section_exists D₀ (oriented B o k) (exterior B o k) hi he.ge p
  exact ⟨w,w.property,funext fun y ↦ (affine_read o D₀ w.val y).trans (hw y)⟩

end Laughlin.Occupied.Cut
