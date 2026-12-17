import Laughlin.ClusterRadii

/-!
# Two angle formulas at magnetic area u

For β we measure a full winding in turns. For α we measure a positive
exchange in half turns. Both real angles have value zero at contact.
-/
noncomputable section
namespace Laughlin.Chart.Group
open MeasureTheory Real Filter Tracer Tracer.Plasma Sphere Finset
open scoped RealInnerProductSpace ComplexConjugate Topology

variable {n m : ℕ} {z w : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {P : Angle ν} {B : Axes μ d P}
  {C : Affine μ d} (S : Section V J n (m+3)) (U : Isometry C S)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
open Set

def axialAngle (u : ℝ) :=
  angle S 0 (axial (u/↑(n+1:ℕ))) (2*π) / (2*π)

def exchangeAngle (S : Section V J n (3+3)) (u : ℝ) :=
  let z := symmetric (u/↑(n+1:ℕ))
  angle S z (-z) π / π

@[simp] theorem axial_contact : axialAngle S 0 = 0 := by simp [axialAngle,contact]
@[simp] theorem exchange_contact (S : Section V J n (3+3)) :
    exchangeAngle S 0 = 0 := by simp [exchangeAngle,contact]

theorem range (hu : u ∈ Ioo (0:ℝ) ↑(n+1:ℕ)) : u / ↑(n+1:ℕ) ∈ Ico (0:ℝ) 1 :=
  ⟨div_nonneg hu.1.le (by positivity),(div_lt_one (by positivity)).mpr hu.2⟩

variable [FiniteDimensional ℝ E]

include U skew in
theorem winding_formula (B : Axes μ d P) (a : X) (hu : u ∈ Ioo (0:ℝ) ↑(n+1:ℕ)) :
    axialAngle S u =
    m - (1-u/↑(n+1:ℕ))*u*Guest.slope (Guest.profile B 3 m a n) u := by
  obtain ⟨h₁,h₂⟩ := axial_props (range hu)
  rw [axialAngle,evaluate S U skew B a hu (by rw [h₁,mul_div_cancel₀ _ (by positivity)]),
    h₂,mul_div_cancel_left₀ _ (by positivity)]

include skew in
theorem exchange_formula (B : Axes μ d P) (a : X) (S : Section V J n (3+3))
    (U : Isometry C S) (hu : u ∈ Ioo (0:ℝ) ↑(n+1:ℕ)) :
    exchangeAngle S u =
    3 - √(1-u/↑(n+1:ℕ))*u*Guest.slope (Guest.profile B 3 3 a n) u := by
  obtain ⟨h₁,h₂⟩ := symmetric_props (Guest.normalized n ⟨hu.1.le,hu.2.le⟩)
  dsimp only [exchangeAngle]
  rw [evaluate S U skew B a hu (by rw [h₁,mul_div_cancel₀ _ (by positivity)]),
    h₂,mul_div_cancel_left₀ _ pi_ne_zero,Nat.cast_ofNat]

end Laughlin.Chart.Group
