import Laughlin.ShortArcs

/-! # The routes and individual probes for the mobile problem -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Tracer Tracer.Plasma
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def Full.routes (H : Full B) : Routes d where
  motion := moving B
  velocity := by
    rintro γ v ⟨_,⟨F⟩⟩
    exact (norm_nonneg _).trans (F.speed 0)
  continuous := by
    rintro γ v ⟨_,⟨F⟩⟩
    exact F.continuous
  shortest := H.shortest
  latitude x y c r hr hu hx hy := latitude_path B hr hu
    ((B.area.symm c x).trans hx) ((B.area.symm c y).trans hy)

namespace Marked
variable [NeZero m] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (M : Marked B n ℓ r A s)

theorem probes (i : Fin m) (γ : ℝ → X) (v : ℝ) (hv : moving B γ v) (t : ℝ)
    (ht : γ t = A i) :
    ∃ (p : Probe M.surface ν) (w D : ℝ) (q : ℝ → X → ℝ),
      Variation d γ q D ∧ |w| ≤ v/ℓ ∧ (∀ x, q t x = w*p.k x) ∧
        p.c i = 0 ∧ ∀ j, j ≠ i → p.c j = p.k (A j) := by
  obtain ⟨a,⟨F⟩⟩ := hv
  obtain ⟨k,hk,he⟩ := F.scale t M.units.pos
  rw [ht] at hk
  have hp : 0 ≤ v := (norm_nonneg _).trans (F.speed t)
  exact ⟨M.probe hk (M.marked_allowed i),_,_,_,F.variation,
    (abs_of_nonneg (div_nonneg hp M.units.pos.le)).le,he,hk.self,fun _ _ ↦ rfl⟩

end Marked
end Laughlin.Sphere
