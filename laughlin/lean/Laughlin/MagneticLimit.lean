import Laughlin.ProfileLimit

/-! # The one- and three-guest thermodynamic profiles -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Filter Sphere Finset
open scoped RealInnerProductSpace Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {n k m j : ℕ} {K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

open Guest

structure MagneticLimit (q : ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop
    extends ProfileLimit F f where
  laws : ∀ n, Laws 3 q (n+1) (F n)
  tail : MagneticTail q F

namespace PolarSystems

theorem single (H : PolarSystems B 1) (D : Regular B) (a : X) :
    MagneticLimit 1 (profile B 3 1 a) (curve 1 false) := by
  obtain ⟨g,U⟩ := H.uniform a le_rfl
  exact ⟨U.profiles false 1 (H.one a),laws D (by norm_num) (by norm_num) a,
    one_tail (H.base a le_rfl) a⟩

theorem triple (H : PolarSystems B 0) (D : Regular B) (a : X) :
    MagneticLimit 3 (profile B 3 3 a) (curve 0 true) := by
  obtain ⟨g,U⟩ := H.uniform a zero_le_one
  exact ⟨U.profiles true 0 (H.three a),laws D (by norm_num) (by norm_num) a,
    three_tail (H.base a zero_le_one) a⟩

end PolarSystems

end Laughlin.Rim
