import Laughlin.GlobeRotate

/-! # From the cap law at one pole to all sphere axioms -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}
variable (A C : Turn) (a x y : Point)
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} (R : Sphere.Angle ν) (t : Θ)
variable {μ : Measure Point}

structure Round (μ : Measure Point) : Prop where
  preserve : ∀ A, MeasurePreserving (act A) μ μ
  area : ∀ r : ℝ, 0 < r → r ≤ 1 → μ.real {x | ‖x.val true‖ ≤ r} = r^2

namespace Round
variable (G : Round μ)

include G in
theorem cap (r : ℝ) (h : 0 < r) (hu : r ≤ 1) : μ.real {x | chord a x ≤ r} = r^2 := by
  let s : Set Point := {x | ‖x.val true‖ ≤ r}
  have hs : MeasurableSet s := measurableSet_le (component true).norm measurable_const
  have he : {x | chord a x ≤ r} = act (frame a) ⁻¹' s := by
    ext x
    change chord a x ≤ r ↔ ‖v a x‖ ≤ r
    rw [norm_v]
  rw [he,measureReal_def,(G.preserve _).measure_preimage hs.nullMeasurableSet]
  exact G.area _ h hu

variable [IsProbabilityMeasure μ]
theorem growth_of_caps {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → ℝ) (meas : Measurable f) (nn : ∀ x, 0 ≤ f x)
    (law : ∀ r, 0 < r → r ≤ 1 → P.real {x | f x ≤ r} = r^2) :
    Tracer.AreaGrowth P f 1 where
  meas := meas
  nn := nn
  total := measureReal_le_one
  ball r hr := by
    rcases le_total r 1 with h|h
    · rw [law _ hr h,one_mul]
    apply measureReal_le_one.trans
    rw [one_mul]
    exact one_le_pow₀ h

include G in
theorem growth : Tracer.AreaGrowth μ (chord x) 1 := by
  have hm : Measurable (chord x) := by
    rw [show chord x = fun y ↦ ‖v x y‖ from funext fun y ↦ (norm_v x y).symm]
    exact (meas_v x).norm
  have hn (y) : 0 ≤ chord x y := by rw [← norm_v]; exact norm_nonneg _
  exact growth_of_caps (chord x) hm hn (cap x G)

include G in
theorem geometry : Tracer.SphereArea μ chord where
  meas := chord_meas
  area x := growth x G
  symm := chord_sym
  triangle x y z := triangle y x z
  self := chord_self
  cap x := cap x G
  unit := chord_le

def axes : Sphere.Axes μ chord R where
  area := geometry G
  v := v
  meas := meas_v
  norm := norm_v
  det := det
  transition := transition
  ring := ringPoint
  level a _ hr hu _ := level a hr hu
  param a _ hr hu _ := on_ring a hr hu
  rot a := rotate a R
  measurable a := measurable_rotation a R
  preserve a t := G.preserve (orbit a R t)
  dist a t x := bound a x R t
  phase a t x := angular a x R t

theorem regular : Sphere.Regular (G.axes R) where
  separate := unique
  ring := ring_meas

end Round
end Laughlin.Occupied.Globe
