import Laughlin.Collisions
import Laughlin.PolarIdeal
import Laughlin.PolarEvaluation

/-! # Injectivity and the zero-mode ideal in the normalized polynomial model -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart Cut
variable {p : Config m} 
variable {B} (D₀ : Regular B)
  {w : Space (k+2+1)} {v : Space (k+2+1)}
open Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

include o D₀ in
theorem faithful (n : ℕ) :
    Set.InjOn (evaluation (k+2) n) ↑(sector (k+2+1) n) := by
  intro u hu v hv h
  rw [evaluation,LinearMap.smul_apply,LinearMap.smul_apply] at h
  exact Cut.injective o D₀ hu hv (smul_right_injective _
    (inv_ne_zero (count_pos n).ne') h)

include o D₀ in
theorem constraints (hm : m ≤ k+2) (hw : w ∈ sector _ n) :
    w ∈ Cut.zero (sites p) (k+2) ↔ Extra p (k+2) (evaluation _ n w) := by
  rw [evaluation,LinearMap.smul_apply,← map_smul,← ideal o D₀ hm ((sector _ _).smul_mem _ hw)]
  refine ⟨(Cut.zero _ _).smul_mem _,fun h ↦ ?_⟩
  simpa only [smul_inv_smul₀ (count_pos n).ne'] using (Cut.zero _ _).smul_mem (count n) h

include o D₀ in
theorem section_exists (he : flux n m ≤ k+2) (p : Config m) :
    ∃ w : Space (k+2+1), w ∈ sector _ n ∧ evaluation _ n w = wave p := by
  let W := vac B o k n
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (exists_sector (show n ≤ k+2+1 by unfold flux at he; omega))
  have hi := W.create_vacuum (oriented B o k) hu hn
  obtain ⟨w,hw⟩ := W.section_exists D₀ (oriented B o k) (exterior B o k) hi he p
  refine ⟨_,(sector _ _).smul_mem (count n) w.property,?_⟩
  rw [evaluation,LinearMap.smul_apply,map_smul,inv_smul_smul₀ (count_pos n).ne']
  exact funext fun y ↦ (affine_read o D₀ w.val y).trans (hw y)

end Laughlin.Occupied.Polar
