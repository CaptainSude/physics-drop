import Laughlin.LoopBound
import Laughlin.LoopAway
import Laughlin.SharpExchange

/-! # Uniform control of the gap and connection on a fixed braid -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
open Transport Transport.Assembly
open scoped RealInnerProductSpace
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R} {C : Affine μ d}
  {K δ ε : ℝ}

structure Control (C : Affine μ d) (z : ℝ → Config m) (N : ℕ) (K ε : ℝ) : Prop where
  wide : ∃ u, active K 1 m u ∧ Medium.ApartAlong d C N z u
  error : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {J : E →L[ℝ] E} (S : Section V J N m),
    Chart.Isometry C S → (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) → ∀ t ∈ Set.Icc (0:ℝ) 1,
      |S.connection (z t) (speed z t) - modelConnection N (z t) (speed z t)| ≤ ε

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Loop.common [NeZero m] (P : Loop z) (B : Sphere.Axes μ d R) (C : Affine μ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, Tracer.Apart d δ (C.point ∘ z t) := by
  obtain ⟨δ,hδ,h₁,h⟩ := P.spacing
  refine ⟨δ,hδ,h₁,fun t ht i j hij ↦ ?_⟩
  have he := h t ht i j hij
  rwa [← C.dist,sqrt_sq ((B.area.area _).nn _)] at he

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem scaled (B : Sphere.Axes μ d R) {A : Fin m → X} (h : Tracer.Apart d δ A)
    (N : ℕ) : Tracer.Apart (distance d N) (100*(δ/100*√N)) A := by
  intro i j hij
  have hn := (B.area.area (A i)).nn (A j)
  have hu := Real.arcsin_nonneg.mpr hn
  have he := Real.sin_le hu
  rw [Real.sin_arcsin (by linarith) (B.area.unit _ _)] at he
  unfold distance
  linarith only [mul_le_mul_of_nonneg_left ((h i j hij).trans he) (sqrt_nonneg (N:ℝ)),
    mul_nonneg (sqrt_nonneg (N:ℝ)) hu]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem along {u : ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Tracer.Apart d δ (C.point ∘ z t))
    (hu : u ≤ √N*δ) : Medium.ApartAlong d C N z u :=
  fun t ht i j hij ↦ hu.trans
    (mul_le_mul_of_nonneg_left (h t ht i j hij) (sqrt_nonneg _))

end Laughlin.Braid
