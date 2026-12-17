import Laughlin.SphereFamily

/-!
# The three size regimes for the physical Laughlin integral

The initial segment, geometric scale and reference configuration
have been removed. All three laws refer to the same explicit integral
over the electronic positions.
-/
noncomputable section
namespace Laughlin.Transport
open Sphere MeasureTheory Tracer Tracer.Plasma Filter Real
open scoped Topology
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {R : Angle ν}
  {B : Axes μ d R} {m : ℕ}

namespace Systems

theorem diffuse (S : Systems B (m+1)) (hm : m+1 < 6) :
    Integrable (fun x ↦ weight (matrix d x)) (configMeasure μ (m+1)) ∧
    0 < (∫ x, weight (matrix d x) ∂configMeasure μ (m+1)) ∧
    Tendsto (fun N : ℕ ↦ ∫ x, |normalized (configMeasure μ (m+1)) (Z μ d N) x -
      normalized (configMeasure μ (m+1)) (fun y ↦ weight (matrix d y)) x|
      ∂configMeasure μ (m+1)) atTop (𝓝 0) := by
  obtain ⟨j,⟨H⟩⟩ := S.family
  obtain ⟨hi,hp,h⟩ := below_six H hm
  exact ⟨hi,hp,(tendsto_add_atTop_iff_nat j).mp h⟩

theorem transition (S : Systems B 6)
    {Y : Type*} [MeasurableSpace Y] {σ : Measure Y} [IsProbabilityMeasure σ]
    {e : Y → Y → ℝ} {a b : Y} {C : ℝ}
    (atlas : Six.Atlas μ d σ e a b C) (rigid : RigidSphere μ d) :
    CriticalLaw μ d (fun N : ℕ ↦ log (N:ℝ)/2) (Z μ d) := by
  obtain ⟨j,⟨H⟩⟩ := Systems.family (m := 5) S
  have h := six atlas rigid H
  exact ⟨fun z ↦ (tendsto_add_atTop_iff_nat j).mp (h.uniform z),
    fun ε he ↦ (tendsto_add_atTop_iff_nat j).mp (h.collapse ε he),
    fun M ↦ (tendsto_add_atTop_iff_nat j).mp (h.escape M)⟩

theorem concentrated (S : Systems B (m+1)) (hm : 6 < m+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (∀ M : ℝ, 1 ≤ M →
        probability (configMeasure μ (m+1)) (Z μ d N) {x | M/√N < size d x} ≤
          C * M^((2:ℝ)-↑(m+1)/3)) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 →
        probability (configMeasure μ (m+1)) (Z μ d N) {x | size d x < b/√N} ≤
          C * b^(2*m)) := by
  obtain ⟨j,⟨H⟩⟩ := S.family
  obtain ⟨C,hc,h⟩ := above_six H hm
  refine ⟨C,hc,eventually_atTop.mpr ⟨j,fun N hN ↦ ?_⟩⟩
  simpa only [Nat.sub_add_cancel hN] using h (N-j)

end Systems
end Laughlin.Transport
