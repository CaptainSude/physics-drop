import Laughlin.GlobeTransition

/-! # Borel circles at prescribed chordal radius -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}
variable (A C : Turn) (a x y : Point)
variable {t : ℝ}

def ringPoint (t : ℝ) (z : ℂ) :=
  act (frame a).back (pt (pair (Sphere.height t) (t*z)))

theorem measurable_pair {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ pair (f x) (g x)) := by
  apply measurable_pi_lambda
  intro i
  cases i
  · exact hf
  exact hg

theorem ring_meas : Measurable (fun p : ℝ × ℂ ↦ ringPoint a p.1 p.2) := by
  apply (measurable_act _).comp
  apply measurable_pt.comp
  apply measurable_pair
  · unfold Sphere.height
    fun_prop
  fun_prop

theorem ring_unit (ht : 0 ≤ t) (hu : t ≤ 1) (hz : ‖z‖ = 1) :
    br (pair (Sphere.height t) (t*z)) (pair (Sphere.height t) (t*z)) = 1 := by
  rw [square]
  simp only [pair,↓reduceIte,Bool.false_eq_true,norm_mul,hz,mul_one,Complex.norm_of_nonneg ht,
    Complex.norm_of_nonneg (Sphere.height_nn t),Sphere.height_sq ht hu,sub_add_cancel,
    Complex.ofReal_one]

theorem on_ring (ht : 0 < t) (hu : t < 1) (hz : ‖z‖ = 1) :
    v a (ringPoint a t z) = t*z := by
  rw [v,chart,ringPoint,act_forward,
    fixed_first (Sphere.height_pos ht.le hu) (ring_unit ht.le hu.le hz) rfl]
  rfl

theorem level (ht : 0 < t) (hu : t < 1) (hz : ‖z‖ = 1) :
    chord a (ringPoint a t z) = t := by
  rw [← norm_v,on_ring a ht hu hz,norm_mul,Complex.norm_of_nonneg ht.le,hz,mul_one]

end Laughlin.Occupied.Globe
