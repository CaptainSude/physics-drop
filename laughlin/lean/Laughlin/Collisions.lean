import Laughlin.UniformContact
import Laughlin.PluralSphere

/-!
# The gap and ground state through arbitrary collisions

Every list of pins on the projective sphere is permitted. The distance
bounds are on the whole occupation space. At the indicated filling,
the zero projection is rank one over the complex numbers. Its generating
vector is characterized by a homogeneous polynomial identity on every
electron spinor configuration.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Occupied.Globe Filter Chart
open scoped Topology

theorem sphere_ground {N m : ℕ} (h : 2 ≤ flux N m) (A : Fin m → Transport.Orbital.Pair)
    (ha : ∀ i, A i ≠ 0) : Cut.SphereLine N (flux N m) A :=
  Cut.global_line h (ground h) ha

theorem collisions (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ A : Fin m → Point,
      Cut.Bounds N Globe.chord A (fun i ↦ (A i).val) C ∧
      Cut.SphereLine N (flux N m) (fun i ↦ (A i).val) := by
  obtain ⟨C,hC,ht⟩ := contact m
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,eventually_ge_atTop 2] with N hn hu
  intro A
  refine ⟨hn A,sphere_ground (by unfold flux; omega) _ (fun i hs ↦ ?_)⟩
  have he := (A i).property.1
  change (A i).val = 0 at hs
  simp [hs,Transport.Orbital.inner] at he

end Laughlin.Statistics
