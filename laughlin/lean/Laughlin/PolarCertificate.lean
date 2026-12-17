import Laughlin.PolarInvariance
import Laughlin.PolarDisk

/-! # Common-flux identities with all geometry and filling parameters eliminated -/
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

structure PolynomialModel (q : ℕ) : Prop where
  faithful : ∀ n, Set.InjOn (evaluation q n) ↑(sector (q+1) n)
  pure : ∀ {n r} {w : Space (q+1)}, w ∈ sector _ n → Split.Pure r (evaluation q n w) →
    Fixed r w
  space : ∀ {n m} {w : Space (q+1)}, m ≤ q → w ∈ sector _ n →
    (w ∈ kernelAt q m ↔ Extra (0 : Config m) q (evaluation q n w))
  complete : ∀ {n m}, flux n m ≤ q → ∀ p : Config m,
    ∃ w : Space (q+1), w ∈ sector _ n ∧ evaluation q n w = wave p

include o D₀ in
theorem polynomial : PolynomialModel (k+2) where
  faithful := faithful o D₀
  pure h := fixed o D₀ h
  space hm h := constraints o D₀ hm h
  complete hm p := section_exists o D₀ hm p

namespace PolynomialModel
variable {r : ℕ} (A : PolynomialModel q) {u : Space (q+1)}

include A in
theorem normalized (he : flux n m ≤ q) :
    ∃ (w : Space (q+1)) (c : ℝ), w ∈ sector _ n ∧ ‖w‖ = 1 ∧ 0 < c ∧
      evaluation q n (c • w) = Rim.polarWave m := by
  obtain ⟨w,hw,hp⟩ := A.complete he 0
  have hn : w ≠ 0 := by
    obtain ⟨z,hz⟩ := Chart.exists_regular (n := n) (0 : Config m)
    intro hh
    apply wave_ne hz
    rw [← hp,hh,map_zero,Pi.zero_apply]
  have hx := norm_pos_iff.mpr hn
  refine ⟨_,_,(sector _ _).smul_mem (‖w‖⁻¹) hw,?_,hx,?_⟩
  · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hx.ne']
  rw [smul_inv_smul₀ hx.ne',hp]
  rfl

include A in
theorem angular (hu : u ∈ sector _ n) (hd : Split.Pure r (evaluation _ n u)) (m : ℕ) :
    (kernelAt q m).starProjection u ∈ sector _ n ∧
    Split.Pure r (evaluation _ n ((kernelAt q m).starProjection u)) :=
  ⟨number_projection _ hu,fixed_pure (fixed_projection (A.pure hu hd) _) _⟩

end PolynomialModel
end Laughlin.Occupied.Polar
