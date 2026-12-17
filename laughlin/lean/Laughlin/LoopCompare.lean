import Laughlin.LoopUniform

/-! # The two independent contributions to the phase error -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics
open scoped RealInnerProductSpace
variable {E α β X Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {K t ℓ r : ℝ} {n m : ℕ} {z : ℝ → Config m}
  {A : Motion E} {V : Submodule ℝ E} {J : Op E}


open Braid Real
namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J (n+2) m)
  (h : V ≠ ⊥) (H : Single M.T K) (P : Loop z) {C T u : ℝ}
  (L : Spin.Arc.Rates (M.H ∘ z) (C*√(n+2:ℕ)) (C*(n+2:ℕ)))

theorem return_bound (hn : 3 ≤ n+2) (hm : m ≤ n+2+2)
    {ε : ℝ} (G : Control M.C z (n+2) K ε) (ht : 0 < T) (hc : 0 ≤ C) :
    ‖M.overlapAt h H P L ht - Braid.phase (angleAt (n+2) z)‖ ≤
      timeCost (Dynamics.cost K m) C * ((n+2:ℕ)/T) + 2*ε := by
  obtain ⟨u,hu,hs⟩ := G.wide
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (M.loop_error h H P L hn hm hu hs ht hc) (P.accuracy (M.loopFrame h H P L).cont ?_))
  intro t ht
  rw [← M.loop_connection h H P L]
  exact G.error (M.basis h) (M.metric h) M.complex_skew _ ht

theorem rates (hC : Spin.Arc.Bound z C) (hm : m ≤ n+2+2) :
    Spin.Arc.Rates (M.H ∘ z) (C*√(n+2:ℕ)) (C*(n+2:ℕ)) := by
  have hq : flux (n+2) m ≤ 4*(n+2) := by unfold flux; omega
  exact hC hq (M.L.spin M.G.U M.G.hu M.C M.oriented) M.T.interaction

end Medium
end Laughlin.Transport.Assembly
