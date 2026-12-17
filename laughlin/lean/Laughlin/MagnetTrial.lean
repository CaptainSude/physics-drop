import Laughlin.MagnetDevice

/-! # From the finite matrix evolution to the measured amplitude -/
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

include H h track in
set_option maxHeartbeats 700000 in
theorem reading (ht : 0 < T) :
    ∃ Y : Microscopic.Trial (Orbital.chart D o) (n+2) z K a T,
      Lab.amplitude (n+2) z T = Y.amplitude := by
  let U := sample D o (n+2) 2 hq g
  let M := U.medium
  let A := M.motion U.occupied H track
  refine ⟨{
    E := U.E
    A := A
    S := M.basis U.occupied
    norm := M.metric _
    init := (M.init U.occupied H track).symm
    run := A.evolution ht
    H := M.T.interaction
    O := M.O
    spin := M.L.spin M.G.U M.G.hu M.C M.oriented
    path := fun _ ↦ rfl
    lab := fun t _ ↦ deviceAt D o hq g H h track t
  },?_⟩
  exact Lab.reading D o hq g H track ht (U.observes H track ht)

end Laughlin.Occupied.Magnet
