import Laughlin.GlobeChord

/-! # The two normalized chart coordinates at an arbitrary pole -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}
variable (A C : Turn) (a x y : Point)

def frame := aligned a.val a.property.1 1 norm_one
def chart := act (frame a) x
def v := (chart a x).val true
def gauge := phase ((frame a).f x.val)

theorem chart_val : (chart a x).val = gauge a x • (frame a).f x.val := act_val ..

theorem gauge_unit : ‖gauge a x‖ = 1 := phase_unit (preserve_unit _ x.property.1)

theorem frame_first (r : Pair) : (frame a).f r false = br a.val r := rfl

theorem frame_last (r : Pair) : (frame a).f r true = cross a.val r := by
  change (1:ℂ) * br (mate a.val) r = _
  simp only [one_mul,mate,Transport.Orbital.inner,↓reduceIte,Bool.false_eq_true,map_neg,
    starRingEnd_self_apply,cross]
  ring

theorem frame_det : (frame a).det = 1 := by
  rw [det,cross,frame_first,frame_first,frame_last,frame_last]
  have he := a.property.1
  simp only [cross,Transport.Orbital.inner,Turn.left,Turn.right,pair,
    ↓reduceIte,Bool.false_eq_true] at *
  linear_combination he

theorem norm_v : ‖v a x‖ = chord a x := by
  rw [v,chart_val,Pi.smul_apply,smul_eq_mul,norm_mul,gauge_unit,one_mul,frame_last]
  rfl

theorem height : (chart a x).val false = Sphere.h chord a x := by
  have he : Sphere.height (chord a x) = ‖br a.val x.val‖ := by
    rw [Sphere.height,← eq_sub_of_add_eq (total a x),sqrt_sq (norm_nonneg _)]
  rw [chart,act,pt_first (preserve_unit _ x.property.1),frame_first,Sphere.h,he]

theorem in_chart : (chart a x).val = pair (Sphere.h chord a x) (v a x) := by
  funext i
  cases i
  · exact height a x
  rfl

theorem meas_v : Measurable (v a) := (component true).comp (measurable_act _)

end Laughlin.Occupied.Globe
