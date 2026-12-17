import Laughlin.MagnetSector

/-! # The physical pin energy in the two-hole jet apparatus -/
noncomputable section
namespace Laughlin.Occupied.Magnet
open Chart MeasureTheory Filter Real Transport Transport.Assembly Braid Finset
open scoped Topology RealInnerProductSpace
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {d : X → X → ℝ} {R : Sphere.Angle ν} {B : Sphere.Axes μ d R}
  {N n : ℕ} {z v : ℝ → Config 2} {p : Config 2} {r b T K a t : ℝ}
attribute [local instance] Assembly.Sample.normed Assembly.Sample.inner Assembly.Sample.finite
  Assembly.Sample.measX Assembly.Sample.measΘ Assembly.Sample.probX Assembly.Sample.probΘ
variable (D : Sphere.Regular B) (o : X) (hq : 2 ≤ flux N 2) (g : Gap (flux N 2))
open Jets Cut

theorem energy (p : Config 2) (w : Lab.States N) :
    ⟪w,(sample D o N 2 hq g).medium.H p w⟫ =
    ordinaryCost (flux N 2) (projective B o p) w := by
  let k := spinIndex N 2
  rw [Medium.H,ContinuousLinearMap.add_apply,inner_add_right,
    ContinuousLinearMap.sum_apply,inner_sum,ordinaryCost,Cut.pin]
  refine congrArg₂ (· + ·) (Occupied.energy B o k w) (sum_congr rfl fun i _ ↦ ?_)
  change ⟪w,(system B o k).pin (Sphere.project B o (p i)) w⟫ = _
  exact ((system B o k).pin_form (Sphere.project B o (p i)) w).trans
    (congrArg (fun x ↦ ‖x‖^2) (down_apply B o k (Sphere.project B o (p i)) w))

variable {A : Fin 2 → X}

def ordinary (hq' : 2*2 ≤ flux N 2) (hd : Different d A) :
    Jets.Ordinary d N A (device B o hq hq A) :=
  Cut.ordinary hq hq' hd (basis_ok B o hq A) rfl (compression_sq B o hq hq A)

theorem ordinary_energy (hq' : 2*2 ≤ flux N 2) (hd : Different d A)
    (w : Lab.States N) :
    (ordinary (B := B) o hq hq' hd).energy w =
      ordinaryCost (flux N 2) (rays B o A) w :=
  congrArg₂ (· + ·) (Cut.bulk B o (basis B o _ hq A) hq w) rfl

end Laughlin.Occupied.Magnet
