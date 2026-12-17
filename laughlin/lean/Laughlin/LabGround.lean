import Laughlin.LabInitial

/-! # Identifying every physical initial condition with the unique ground line -/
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

def start (p : Config 2) : States (n+2) :=
  let U := sample D o (n+2) 2 h g
  U.medium.normal U.occupied p

include H in
theorem initial (p : Config 2) (hd : Function.Injective p) :
    Initial (n+2) p (start D o h g p) := by
  let U := sample D o (n+2) 2 h g
  let w := start D o h g p
  have hc : w ∈ U.V := U.medium.belongs U.occupied p
  have hz : U.medium.H p w = 0 := U.medium.at_zero U.occupied p
  have hn : ‖w‖ = 1 := U.medium.unit U.occupied p
  refine ⟨hn,hc,?_,?_⟩
  · rw [← H_eq D o _ h g]
    exact hz
  intro u hu he
  rw [← H_eq D o _ h g] at he
  obtain ⟨a,b,ha⟩ := U.medium.span p H hd hc hz hn (u := u) hu he
  refine ⟨⟨a,b⟩,?_⟩
  rw [scalar]
  exact ha

end Laughlin.Occupied.Lab
