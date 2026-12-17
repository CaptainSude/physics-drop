import Laughlin.BareStock
import Laughlin.SpinOrthogonal

/-! # Both squared overlaps against a fixed pin have mass 1/(q+1) -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Tracer
namespace Vacancy
variable [IsProbabilityMeasure μ]
open Filter Split

theorem integral (B : Axes μ d R) (x : X) (q i : ℕ) (hi : i ≤ q) :
    (∫ y, ‖field B x q i y‖^2 ∂μ) = ((q:ℝ)+1)⁻¹ * Rim.sphere q i := by
  apply Complex.ofReal_injective
  rw [← diagonal_field B x hi,← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [Complex.mul_conj,← Complex.sq_norm])

theorem integrable (B : Axes μ d R) (x : X) (q i : ℕ) :
    Integrable (fun y ↦ ‖field B x q i y‖^2) μ := by
  have hm : Measurable (field B x q i) :=
    ((B.meas x).pow_const _).mul ((B.h_meas x).pow_const _)
  exact Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable 1
    (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (field_le ..))

def bill (B : Axes μ d R) (k : ℕ) (x y : X) :=
  ‖field B x (k+2) 0 y‖^2 + ((k:ℝ)+2)*‖field B x (k+2) 1 y‖^2

theorem finite (B : Axes μ d R) (k : ℕ) (x : X) :
    Integrable (bill B k x) μ :=
  (integrable ..).add ((integrable ..).const_mul _)

theorem mean (B : Axes μ d R) (k : ℕ) (x : X) :
    (∫ y, bill B k x y ∂μ) = 2 / ((k:ℝ)+2+1) := by
  unfold bill
  rw [integral_add (integrable ..) ((integrable ..).const_mul _),integral_const_mul,
    integral B x _ _ (by omega),integral B x _ _ (by omega),Rim.sphere,Rim.sphere,
    Nat.choose_zero_right,Nat.choose_one_right]
  push_cast
  have h : (k:ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

end Vacancy
end Laughlin.Transport.Orbital
