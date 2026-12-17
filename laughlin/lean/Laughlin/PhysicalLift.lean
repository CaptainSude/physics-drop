import Laughlin.ContactLift

/-!
# Physical limit theorems for the one- and three-charge profiles

The positive-radius normalization is fixed by the area u=N d².
Both the asymptotic value and the overshoot refer to the continuous
real lift starting at zero, even when the phase is periodic.
-/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Filter Sphere Finset
open scoped RealInnerProductSpace Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {n k m j : ℕ} {K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Guest Chart.Group Set
variable {f : ℝ → ℝ} {u ε : ℝ}

structure Lifted (r : ℕ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop extends Response r F f where
  contact : ∃ h, Order r f h
  continuous : ContinuousOn (beta r f) (Ici 0)

theorem Uniform.lifted {p : Bool} {C g : ℝ} {r : ℕ} {F : ℕ → ℝ → ℝ}
    (U : Uniform m C g) (h : ∀ k, Bottom k r (planar m p k))
    (L : MagneticLimit r F (curve m p)) : Lifted r F (curve m p) := by
  obtain ⟨t,ht⟩ := U.order (U.contact h)
  exact ⟨U.response L,⟨t,ht⟩,ht.continuous⟩

namespace PolarSystems
attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

omit [IsProbabilityMeasure μ] in
theorem north (H : PolarSystems B m) (a : X) (k : ℕ) : Bottom k m (planar m false k) := by
  obtain ⟨K,_,h⟩ := H
  apply Bottom.planar
  filter_upwards [h,eventually_ge_atTop k] with n hn hk
  obtain ⟨L⟩ := hn a
  letI := L.prob
  have hs : k+2 ≤ n+2 := by omega
  exact (L.layers.bottom_single hs).congr (fun i hi ↦
    L.layers.formula (table m (k+2)) L.radial hs (by unfold Chart.flux; omega) false)

omit [IsProbabilityMeasure μ] in
theorem north_pair (H : PolarSystems B 0) (a : X) (k : ℕ) : Bottom k 3 (planar 0 true k) := by
  obtain ⟨K,_,h⟩ := H
  apply Bottom.planar
  filter_upwards [h,eventually_ge_atTop k] with n hn hk
  obtain ⟨L⟩ := hn a
  letI := L.prob
  have hs : k+2 ≤ n+2 := by omega
  exact (L.layers.bottom_pair hs).congr (fun i hi ↦
    L.layers.formula (table 0 (k+2)) L.radial hs (by unfold Chart.flux; omega) true)

theorem one_lift (H : PolarSystems B 1) (D : Regular B) (a : X) :
    Lifted 1 (profile B 3 1 a) (curve 1 false) := by
  obtain ⟨g,U⟩ := H.uniform a le_rfl
  exact U.lifted (H.north a) (by simpa only [Nat.cast_one] using H.single D a)

theorem three_lift (H : PolarSystems B 0) (D : Regular B) (a : X) :
    Lifted 3 (profile B 3 3 a) (curve 0 true) := by
  obtain ⟨g,U⟩ := H.uniform a zero_le_one
  exact U.lifted (H.north_pair a) (by simpa only [Nat.cast_ofNat] using H.triple D a)

end PolarSystems
end Laughlin.Rim
