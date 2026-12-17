import Laughlin.AngleTail
import Laughlin.ContinuousLift

/-! # At each fixed magnetic radius the physical lifts approach the same angle -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Filter Sphere Finset
open scoped RealInnerProductSpace Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {n k m j : ℕ} {K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Guest Chart.Group Set
variable {f : ℝ → ℝ} {u ε : ℝ}

theorem Response.angles (L : Response m (profile B 3 m a) f)
    (hu : 0 < u) (φ : ℝ → ℝ) (hφ : ContinuousAt φ 1) (h : φ 1 = 1) :
    Tendsto (fun n : ℕ ↦ m-φ (1-u/↑(n+1:ℕ))*u*Guest.slope (profile B 3 m a n) u)
      atTop (𝓝 (beta m f u)) := by
  have h₁ : Tendsto (fun n ↦ Guest.slope (profile B 3 m a n) u) atTop (𝓝 (Guest.slope f u)) := by
    rw [slope_eq (L.smooth u) (L.pos u hu)]
    apply ((L.first hu).div (L.point hu.le) (L.pos u hu).ne').congr'
    filter_upwards [growth.eventually (eventually_gt_atTop u)] with n hn
    exact (slope_eq (Guest.differentiable B a n m ⟨hu,hn⟩)
      ((L.laws n).pos u ⟨hu,hn.le⟩)).symm
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).sub (growth.const_div_atTop u)
  rw [sub_zero] at h₂
  have h₃ := hφ.tendsto.comp h₂
  rw [h] at h₃
  rw [beta,if_neg hu.ne']
  simpa only [one_mul] using (tendsto_const_nhds (x := (m:ℝ))).sub ((h₃.mul_const u).mul h₁)

theorem Response.winding (L : Response m (profile B 3 m a) f)
    (hu : 0 ≤ u) (he : 0 < ε) : ∀ᶠ n in atTop,
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} {C : Chart.Affine μ d}
      (S : Chart.Section V J n (m+3)), Chart.Isometry C S →
        (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) →
          |axialAngle S u - beta m f u| < ε := by
  rcases hu.eq_or_lt with hu|hu
  · subst u
    exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simpa
  filter_upwards [growth.eventually (eventually_gt_atTop u),
      Metric.tendsto_nhds.mp (L.angles hu id continuousAt_id rfl) ε he] with n hn h
  intro E _ _ _ V J C S U sk
  rw [winding_formula S U sk B a ⟨hu,hn⟩]
  rwa [Real.dist_eq] at h

theorem Response.exchange (L : Response 3 (profile B 3 3 a) f)
    (hu : 0 ≤ u) (he : 0 < ε) : ∀ᶠ n in atTop,
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} {C : Chart.Affine μ d}
      (S : Chart.Section V J n (3+3)), Chart.Isometry C S →
        (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) →
          |exchangeAngle S u - beta 3 f u| < ε := by
  rcases hu.eq_or_lt with hu|hu
  · subst u
    exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simpa
  have L' : Response (3:ℕ) (profile B 3 (3:ℕ) a) f := by simpa only [Nat.cast_ofNat]
  filter_upwards [growth.eventually (eventually_gt_atTop u),
      Metric.tendsto_nhds.mp (L'.angles hu Real.sqrt continuous_sqrt.continuousAt sqrt_one)
        ε he] with n hn h
  intro E _ _ _ V J C S U sk
  rw [exchange_formula sk B a S U ⟨hu,hn⟩]
  rwa [Real.dist_eq,Nat.cast_ofNat] at h

end Laughlin.Rim
