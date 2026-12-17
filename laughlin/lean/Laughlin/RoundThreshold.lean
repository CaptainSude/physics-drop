import Laughlin.RoundAtlas
import Laughlin.SphereRigid
import Laughlin.PhysicalLaw

/-! # Critical ground-state distribution with no extra atlas hypotheses -/
noncomputable section
namespace Laughlin
open Sphere MeasureTheory Tracer Tracer.Plasma Filter Real

variable {X L : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ}
  {ν : Measure Θ} [IsProbabilityMeasure ν] {R : Angle ν} {B : Axes μ d R}

theorem Transport.Systems.six (S : Transport.Systems B 6) (D : Regular B) :
    CriticalLaw μ d (fun N : ℕ ↦ log (N:ℝ)/2) (Z μ d) := by
  obtain ⟨a,-⟩ := (show ∀ᵐ _ : X ∂μ, True from Eventually.of_forall (fun _ ↦ trivial)).exists
  exact S.transition (D.atlas a) D.rigid

namespace Motion
variable [NormedAddCommGroup L] [InnerProductSpace ℝ L] {g : ℕ → ℝ}
attribute [local instance] Matter.normed Matter.inner Matter.fiber Matter.electrons
  Matter.real Matter.tower

theorem Matter.threshold {A : Calculus μ d 6 L}
    (D : Matter (n := 5) B A g) (hg : ∀ᶠ N in atTop, 0 < g N) {x : ∀ N, D.H N}
    (hx : ∀ᶠ N in atTop, D.ground N (x N)) (hB : Regular B) :
    CriticalLaw μ d (fun N : ℕ ↦ log (N:ℝ)/2) (D.density x) := by
  obtain ⟨a,-⟩ := (show ∀ᵐ _ : X ∂μ, True from Eventually.of_forall (fun _ ↦ trivial)).exists
  exact D.critical hg hx (hB.atlas a) hB.rigid

end Motion
end Laughlin
