import Laughlin.PlanarAngle

/-! # Common limit of the two axial Berry experiments -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

variable {m : ℕ}

theorem ProfileLimit.flat (L : ProfileLimit (flatProfile m) f) (hu : 0 ≤ u)
    (hp : 0 < u → 0 < f u) :
    Tendsto (fun n ↦ beta m (flatProfile m n) u) atTop (𝓝 (beta m f u)) := by
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  simp only [beta,if_neg h.ne']
  exact tendsto_const_nhds.sub ((flat_slope_limit L h (hp h)).const_mul _)

open Chart
open scoped RealInnerProductSpace
variable {ε : ℝ}

def FlatWinding (m : ℕ) (f : ℝ → ℝ) := ∀ u, 0 ≤ u → ∀ ε, 0 < ε →
    ∀ᶠ n in atTop, ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {V : Submodule ℝ E} {J : E →L[ℝ] E}
      (S : Section V J n (m+3)), FlatNorm S → (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) →
      |flatAngle S u - beta m f u| < ε

theorem FlatWinding.of_limit (L : ProfileLimit (flatProfile m) f)
    (hp : ∀ x, 0 < x → 0 < f x) : FlatWinding m f := by
  intro u hu ε he
  filter_upwards [Metric.tendsto_nhds.mp (L.flat hu (hp _)) ε he] with n hn
  intro E _ _ _ V J S W sk
  rw [flat_formula S W sk hu]
  rwa [Real.dist_eq] at hn

theorem FlatWinding.peak (H : FlatWinding m f) (hu : 0 ≤ u) (he : 0 < ε)
    (hb : m+2*ε < beta m f u) :
    ∀ᶠ n in atTop, ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {V : Submodule ℝ E} {J : E →L[ℝ] E}
      (S : Section V J n (m+3)), FlatNorm S → (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) →
      m+ε < flatAngle S u := by
  filter_upwards [H u hu ε he] with n hn
  intro E _ _ _ V J S W sk
  linarith only [hb,(abs_lt.mp (hn S W sk)).1]

open Sphere

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem PolarSystems.flat_one (H : PolarSystems B 1) (D : Regular B) (a : X) :
    FlatWinding 1 (curve 1 false) :=
  .of_limit (H.plane_one a) (H.one_lift D a).pos

theorem PolarSystems.flat_three (H : PolarSystems B 0) (D : Regular B) (a : X) :
    FlatWinding 3 (curve 0 true) :=
  .of_limit (H.plane_three a) (H.three_lift D a).pos

end Laughlin.Rim
