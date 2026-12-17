import Laughlin.PaceObservation

/-! # Connecting the occupation Hamiltonian to the quantitative phase estimate -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config 2} {r b T : ℝ} {a c : ℂ}
open Transport Transport.Assembly Finset
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  (D : Sphere.Regular B) (o : X)
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
open Braid
variable {K : ℝ} (h : 2 ≤ flux (n+2) 2) (g : Gap (flux (n+2) 2))
  (H : Orbital.Single (sample D o (n+2) 2 h g).T K)
open Dynamics
variable (track : Track r b z v) {f l : ℝ → ℝ} (p : Timing f) (ht : 0 < T)

include H track ht in
theorem assemble (hn : 3 ≤ n+2) (Q : Design 2)
    (hq : 12*Q.β ≤ clearance r b) (hc : 24*r ≤ Q.C) (hu : 3072 ≤ Q.C)
    (hk : 1 ≤ K) (ha : active K Q.a 2 √(n+2:ℕ)) :
    ∃ e : Laughlin.Run (n+2) (Transport.scale hk Q.a Q.C 2 √(n+2:ℕ)) z v K
        (Q.C*√(n+2:ℕ)) (Q.C*(n+2:ℕ)) T,
      ∀ f (p : Timing f), amplitude (n+2) (z ∘ f) T = e.timed p := by
  let U := sample D o (n+2) 2 h g
  let P := U.medium.run U.occupied H track hn ht
  let X := P.experiment track
  refine ⟨X.run track Q hq hc hu hk ha,?_⟩
  intro f p
  exact read_timed D o h g H track p ht

end Laughlin.Occupied.Lab
