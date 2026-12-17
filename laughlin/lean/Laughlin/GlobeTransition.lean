import Laughlin.GlobeFrame

/-! # A common gauge for both transition laws -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}
variable (A C : Turn) (a x y : Point)

theorem cross_scale (r s : Pair) (c f : ℂ) :
    cross (c • r) (f • s) = c * f * cross r s := by
  simp only [cross,Pi.smul_apply,smul_eq_mul]
  ring

theorem wedge : Sphere.wedge chord v a x y =
    -(gauge a x * gauge a y * cross x.val y.val) := by
  calc
    _ = -cross (chart a x).val (chart a y).val := by
      rw [in_chart,in_chart]
      simp only [Sphere.wedge,cross,pair,Bool.false_eq_true,↓reduceIte]
      ring
    _ = _ := by rw [chart_val,chart_val,cross_scale,Turn.wedge,frame_det,one_mul]

theorem det : ‖Sphere.wedge chord v a x y‖ = chord x y := by
  rw [wedge,norm_neg,norm_mul,norm_mul,gauge_unit,gauge_unit,one_mul,one_mul,chord]

theorem overlap : Sphere.dot chord v a x y =
    conj (gauge a x) * gauge a y * br x.val y.val := by
  calc
    _ = br (chart a x).val (chart a y).val := by
      rw [in_chart,in_chart]
      simp [Sphere.dot,Transport.Orbital.inner,pair,Sphere.h]
    _ = _ := by rw [chart_val,chart_val,Turn.first,Turn.second,Turn.metric,mul_assoc]

theorem ratio (b : Point) : (gauge a x * conj (gauge b x)) * gauge b x = gauge a x := by
  rw [mul_assoc,unit_conj (gauge_unit _ _),mul_one]

theorem transition (b : Point) :
    ∃ u : Point → ℂ, (∀ x, ‖u x‖ = 1) ∧
      (∀ x y, Sphere.wedge chord v a x y = u x * u y * Sphere.wedge chord v b x y) ∧
      (∀ x y, Sphere.dot chord v a x y = conj (u x) * u y * Sphere.dot chord v b x y) := by
  let u (x : Point) := gauge a x * conj (gauge b x)
  have he (x) : u x * gauge b x = gauge a x := ratio a x b
  refine ⟨u,fun x ↦ by rw [show u x = _ from rfl,norm_mul,RCLike.norm_conj,
    gauge_unit,gauge_unit,one_mul],?_,?_⟩
  · intro x y
    rw [wedge,wedge,← he x,← he y]
    ring
  intro x y
  rw [overlap,overlap,← he x,← he y,map_mul]
  ring

end Laughlin.Occupied.Globe
