import Laughlin.StillGap
import Laughlin.LabIdentification

/-! # The pinned ground line for any number of distinct points -/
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

variable {K u : ℝ} (h : 2 ≤ flux (n+2) m) (g : Gap (flux (n+2) m))
  (H : Orbital.Single (sample D o (n+2) m h g).T K) (p : Config m)

def line (N q : ℕ) (p : Config m) : Prop :=
  ∃ w : Space (q+1), ‖w‖ = 1 ∧ w ∈ sector _ N ∧ hamiltonian q p w = 0 ∧
    ∀ v ∈ sector _ N, hamiltonian q p v = 0 → ∃ c : ℂ, v = c • w

theorem H_all (w) : (sample D o (n+2) m h g).medium.H p w =
    hamiltonian (spinIndex (n+2) m+2) p w := by
  let k := spinIndex (n+2) m
  rw [Medium.H,hamiltonian,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  refine congrArg₂ (· + ·) (bulk_eq (B := B) o k w) (sum_congr rfl fun i _ ↦ ?_)
  exact pin_eq D o k (p i) w

include H in
theorem ground_line (hd : Function.Injective p) : line (n+2) (flux (n+2) m) p := by
  rw [← flux_value h]
  let U := sample D o (n+2) m h g
  let w := U.medium.normal U.occupied p
  have hc : w ∈ U.V := U.medium.belongs U.occupied p
  have hz : U.medium.H p w = 0 := U.medium.at_zero U.occupied p
  have hn : ‖w‖ = 1 := U.medium.unit U.occupied p
  refine ⟨w,hn,hc,?_,?_⟩
  · rw [← H_all D o h g]
    exact hz
  intro v hv he
  rw [← H_all D o h g] at he
  obtain ⟨a,b,ha⟩ := U.medium.span p H hd hc hz hn (u := v) hv he
  refine ⟨⟨a,b⟩,?_⟩
  rw [scalar]
  exact ha

end Laughlin.Occupied.Lab
