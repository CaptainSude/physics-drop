import Laughlin.PlaneCongruence

/-! # Recovering azimuthal coordinates from spherical distances -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

def equator (B : Axes μ d R) (a x : X) := h d a x * B.v a x

namespace Axes
variable (B : Axes μ d R)

theorem dot_formula (a x y : X) :
    d x y ^ 2 = d a x^2 * (1-d a y^2) + d a y^2 * (1-d a x^2) -
      2 * pairing (equator B a x) (equator B a y) := by
  have aux (z w : ℂ) (r s : ℝ) :
      ‖z*s - (r:ℂ)*w‖^2 = ‖z‖^2*s^2 + ‖w‖^2*r^2 -
        2 * pairing (r*z) (s*w) := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,pairing,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [← B.det a,wedge,equator,equator,h,h,aux,B.norm,B.norm,
    height_sq ((B.area.area a).nn x) (B.area.unit _ _),
    height_sq ((B.area.area a).nn y) (B.area.unit _ _)]

theorem pole_eq (a x : X) (hx : d a x = 1) : equator B a x = 0 := by
  simp [equator,h,hx]

theorem arrow_turn (a : X) (t : Θ) (x : X) :
    equator B a (B.rot a t x) = R.p t * equator B a x := by
  rcases (B.area.unit a x).eq_or_lt with h|h
  · rw [B.pole_eq _ _ ((B.dist a t x).trans h),B.pole_eq _ _ h,mul_zero]
  rw [equator,equator,Sphere.h,Sphere.h,B.dist,B.phase _ _ _ h,mul_left_comm]

theorem arrow_reflect (a x : X) :
    equator B a (mirror B a x) = conj (equator B a x) := by
  have he := Regular.data B a x
  rcases (B.area.unit a x).eq_or_lt with h|h
  · rw [B.pole_eq _ _ (he.1.trans h),B.pole_eq _ _ h,map_zero]
  rw [equator,equator,Sphere.h,Sphere.h,he.1,he.2 h,map_mul,Complex.conj_ofReal]

end Axes

theorem Regular.matching (D : Regular B) (hs : d a x = d a y)
    (he : equator B a x = equator B a y) : x = y := by
  rcases (B.area.unit a x).eq_or_lt with e|hx
  · exact D.antipodes e (hs.symm.trans e)
  refine D.unique hs ?_
  have hp : h d a x ≠ 0 := Complex.ofReal_ne_zero.mpr (height_pos ((B.area.area a).nn x) hx).ne'
  rw [equator,equator,show h d a y = h d a x by rw [h,h,hs]] at he
  exact mul_left_cancel₀ hp he

end Laughlin.Sphere
