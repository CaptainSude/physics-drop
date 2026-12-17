import Laughlin.TripleConnection

/-!
# Exact finite-size angle identity

In an axial chart the factor multiplying the flat logarithmic slope
is 1−u/N. For the symmetric exchange it will be √(1−u/N).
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

theorem norm_slope (B : Axes μ d P) (a : X) (n m : ℕ)
    (hu : u ∈ Set.Ioo (0:ℝ) ↑(n+1:ℕ)) (he : ↑(n+1:ℕ)*chord z w = u) (h : z ≠ w) :
    HasDerivAt (fun s ↦ log (Guest.profile B 3 m a n
        (↑(n+1:ℕ)*chord (shrink z s) (shrink w s))))
      (Guest.slope (Guest.profile B 3 m a n) u *
        (↑(n+1:ℕ) * (-2*compression z w * chord z w))) 0 := by
  have hd := (chord_in h).const_mul (↑(n+1:ℕ):ℝ)
  have hg := Guest.log_diff B a n m hu
  conv at hg => arg 3; rw [← he,← shrink_zero z,← shrink_zero w]
  exact hg.comp 0 hd

variable [FiniteDimensional ℝ E]
include U skew
theorem identity (B : Axes μ d P) (a : X)
    (hu : u ∈ Set.Ioo (0:ℝ) ↑(n+1:ℕ)) (he : ↑(n+1:ℕ)*chord z w = u) :
    statistical S z w =
      m - compression z w * u * Guest.slope (Guest.profile B 3 m a n) u := by
  have h : z ≠ w := by
    rintro rfl
    simp [chord] at he
    exact hu.1.ne he
  have hv := (((metric_in z).const_mul (m:ℝ)).add ((metric_in w).const_mul 3)).const_mul (n:ℝ)
  have hj := ((hv.const_add (log U.c + log (Z μ d (n+1) (fun _ : Fin m ↦ a)))).add
    (norm_slope B a n m hu he h)).sub ((log_in h).const_mul (m:ℝ))
  have he' := (angular_deriv S U skew B.area z w).unique
    (hj.congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds zero_lt_one] with s hs
      have hn : shrink z s ≠ shrink w s :=
        fun e ↦ h (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hs).ne') e)
      exact logarithm S U B a hn))
  unfold statistical smooth
  rw [← he] at he' ⊢
  unfold compression at *
  linarith only [he']

end Laughlin.Chart.Group
