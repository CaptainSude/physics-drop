import Laughlin.MobileRoot

/-! # Fixed-size polynomial data from the electronic calculation -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Real Finset MeasureTheory Sphere Chart
open Transport.Orbital Cut
open scoped ComplexConjugate InnerProductSpace
variable {n q k m N : ℕ} {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {A : Fin m → X}
variable (B : Axes μ d R) (o : X)

theorem spin (A : Fin m → X) (i) : rays B o A i ≠ 0 := by
  intro he
  have h := Turn.ray_unit B o (A i)
  change Transport.Orbital.ray B o (A i) = 0 at he
  simp [he,Transport.Orbital.inner] at h

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {B} (D : Regular B)

include D in
theorem complete (he : k+2 = flux n m) (A : Fin m → X) :
    SphereLine n (k+2) (rays B o A) := by
  rw [he]
  refine global_line (by omega) ?_ (spin B o A)
  rw [← he]
  exact Cut.ground o D he

include D in
theorem have_realization (he : k+2 = flux n m) :
    Nonempty (Motion.Homogeneous B o n (m := m) (state B o n (k+2))) := by
  exact ⟨{
    value := value B o _ _
    faithful := faithful B o (k := k) _
    norm := value_norm B o
    formula := fun A x ↦ at_positions B o _ (exact B o (complete o D he A)) x }⟩

end Laughlin.Occupied.Mobile
