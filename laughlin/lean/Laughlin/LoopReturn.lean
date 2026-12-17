import Laughlin.LoopMeasurement

/-! # Finite return estimate at a fixed flux -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config m} {r b T : ℝ} {a c : ℂ}
open Transport Transport.Assembly Finset
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  (D : Sphere.Regular B) (o : X)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ

variable {K u : ℝ} (h : 2 ≤ flux (n+2) m) (g : Gap (flux (n+2) m))
  (H : Orbital.Single (sample D o (n+2) m h g).T K)
open Braid
variable (P : Loop z) {C ε : ℝ}
  (L : Spin.Arc.Rates ((sample D o (n+2) m h g).medium.H ∘ z)
    (C*√(n+2:ℕ)) (C*(n+2:ℕ))) (ht : 0 < T)

include H P ht in
theorem returned (hn : 3 ≤ n+2) (hm : m ≤ n+2+2)
    (hC : 0 ≤ C) (hL : Spin.Arc.Bound z C)
    (G : Control (Orbital.chart D o) z (n+2) K ε) :
    (∃! a, braid (n+2) z T a) ∧
    ‖result (n+2) z T - Braid.phase (angleAt (n+2) z)‖ ≤
      timeCost (Dynamics.cost K m) C * ((n+2:ℕ)/T) + 2*ε := by
  let U := sample D o (n+2) m h g
  have hd := U.medium.rates hL hm
  refine ⟨measured_loop D o h g H P hd ht,?_⟩
  rw [loop_result D o h g H P hd ht]
  exact U.medium.return_bound U.occupied H P hd hn hm G ht hC

end Laughlin.Occupied.Lab
