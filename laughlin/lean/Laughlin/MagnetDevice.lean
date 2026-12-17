import Laughlin.MagnetEnergy

/-! # Realization of the magnetic apparatus along the whole trajectory -/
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
variable (D : Sphere.Regular B) (o : X) (hq : 2 ≤ flux (n+2) 2) (g : Gap (flux (n+2) 2))
open Jets Cut
variable (H : Orbital.Single (sample D o (n+2) 2 hq g).T K)
  (h : Bundle μ d (n+2) K a (Cut.length (n+2)) (Cut.column B o (n+2) 2))
  (track : Track r b z v)

set_option maxHeartbeats 800000 in
def deviceAt (h : Bundle μ d (n+2) K a (Cut.length (n+2)) (Cut.column B o (n+2) 2))
    (track : Track r b z v) (t : ℝ) :
    let U := sample D o (n+2) 2 hq g
    Microscopic.Lab (A := U.medium.motion U.occupied H track)
      (Orbital.chart D o) (U.medium.basis U.occupied) (z t) K a t := by
  intro U
  let q := flux (n+2) 2
  have hb : 2*2 ≤ q := by unfold q flux; omega
  let A := (Orbital.chart D o).point ∘ z t
  have hd : Different d A := different (Orbital.chart D o) B.area track t
  refine {
    U := Space (q-2+1)
    Y := RowSpace q (q-2+1)
    Z := RowSpace q (q+1)
    ℓ := Cut.length (n+2)
    D := Cut.column B o (n+2) 2
    compressed := h
    lift := device B o hq hq A
    point := ordinary (B := B) o hq hb hd
    form := fun w ↦ (energy D o hq g (z t) w).trans (ordinary_energy (B := B) o hq hb hd w).symm
    number := ?_
    lll := sector_zero (A := U.medium.motion U.occupied H track) U.medium H U.occupied rfl
  }
  change ∀ x ∈ sector _ (n+2), (device B o hq hq A).zeroSpace.starProjection x ∈ sector _ (n+2)
  rw [exact_zero]
  intro x hx
  exact number_projection _ hx

end Laughlin.Occupied.Magnet
