import Laughlin.Components

/-! # The connection computed from the unscreened wavefunction -/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Finset Complex Tracer Tracer.Plasma Dynamics
open scoped RealInnerProductSpace

variable {n m : ℕ} {X Θ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : X → X → ℝ} {ν : Measure Θ} {s : Scale}
  {G : Surface (volumeN μ n) Θ s m} {C : Affine μ d} {z : ℝ → Config m} {v : Config m}
  {A : Dynamics.Motion E} {S : Section A.V A.J n m} {t : ℝ}
  {T : Tests} {P : Gas G T}

namespace Components
variable (B : Components C G ν (z t) v) (U : Isometry C S) (geo : SphereArea μ d)
  (hn : n ≠ 0) (hρ : Marginal μ d (C.point ∘ z t) n P.ρ)
  (F : Dynamics.Frame A) (hz : velocity z v t)

include U geo hn hρ

omit [FiniteDimensional ℝ E] in
theorem log_norm :
    HasDerivAt (fun u ↦ Real.log (‖S.vector (B.a u)‖^2))
      ((∑ i, B.speed i * (B.p i).field P) +
        n * ∑ i, metricLog (z t i) (I * v i)) 0 := by
  have h (i : Fin m) : HasDerivAt (fun u ↦ Real.log (metric (B.a u i)))
      (metricLog (z t i) (I * v i)) 0 := by
    have hi := metric_log_deriv (B.direction i)
    rw [B.initial] at hi
    exact hi
  have h₁ := HasDerivAt.fun_sum (u := univ)
    (A := fun i u ↦ Real.log (metric (B.a u i))) (fun i _ ↦ h i)
  have h₂ := B.force P geo hn hρ
  simp only [U.log_eq geo]
  exact ((((h₁.const_mul (n:ℝ)).add h₂).const_add (Real.log U.c))).congr_deriv (add_comm ..)

include F hz

theorem derivative (hv : G.N = n) :
    2 * (I * S.matrix z t).re / ‖S.vector (z t)‖^2 =
      (∑ i, B.speed i * (B.p i).field P) + G.N * ∑ i, metricLog (z t i) (I * v i) := by
  rw [hv]
  exact (rotated_log F S hz B.direction B.initial (U.nonzero geo _)).unique
    (B.log_norm U geo hn hρ)

def tangent (hd : Function.Injective (z t)) (hv : G.N = n) :
    Tangent P ν (z t) v where
  p := B.p
  speed := B.speed
  speed_bound := B.speed_bound
  geometry := B.geometry hd
  inner := S.matrix z t
  sqNorm := ‖S.vector (z t)‖^2
  positive := U.nonzero geo _
  normDerivative := B.derivative U geo hn hρ F hz hv

theorem connection (hd : Function.Injective (z t)) (hv : G.N = n)
    (he : Aligned F (fun u ↦ S.vector (z u)) t) :
    F.berry t = (B.tangent U geo hn hρ F hz hd hv).berry :=
  (imaginary_derivative F (S.differentiate hz) he (U.nonzero geo _)).symm

end Components
end Laughlin.Chart
