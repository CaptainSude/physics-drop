import Laughlin.ShellIdentity

/-!
# The exact Gauss matrix of disjoint circles

For a ring of half-chord radius r the normalized area is r². The
outward flux is 1−r² at the center and −r² at every exterior point.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Filter
open scoped ComplexConjugate
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν] {R : Angle ν}
  (B : Axes μ d R) (a : X) {r w : ℝ} (hr : 0 < r) (hu : r < 1) (hw : 0 < w)

/-- The radius derivative is taken in the outward unit direction in
spinor coordinates, with speed w. -/
def radial (B : Axes μ d R) (a : X) (r w : ℝ) (t : Θ) :=
  kernel B a (B.ring a r (R.p t)) (w*R.p t)

def circumference (r w : ℝ) := r * height r / (2*w)

omit [IsProbabilityMeasure ν] in
theorem radial_field (hw : 0 ≤ w) (r : ℝ) (t : Θ) :
    Field B w (B.ring a r (R.p t)) (radial B a r w t) :=
  ⟨a,_,by rw [norm_mul,R.unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw],rfl⟩

include hr hu

omit [IsProbabilityMeasure ν] in
theorem radial_eq (t : Θ) (x : X) :
    radial B a r w t x = 2 * ((
      ((w:ℂ)*r*B.v a x) + (w*height r*h d a x)*R.p t) /
      (-(height r * B.v a x) + (r*h d a x)*R.p t)).re := by
  have he : h d a (B.ring a r (R.p t)) = height r := by
    rw [h,B.level a r hr hu _ (R.unit t)]
  rw [radial,kernel,dot,wedge,he,B.param a r hr hu _ (R.unit t),map_mul,conj_ofReal]
  have hp : R.p t * conj (R.p t) = 1 := by rw [mul_conj,← Complex.sq_norm,R.unit]; simp
  congr 3
  · linear_combination (w*r*B.v a x)*hp
  ring

include hw

theorem center_flux :
    Integrable (fun t ↦ radial B a r w t a) ν ∧
    circumference r w * (∫ t, radial B a r w t a ∂ν) = 1-r^2 := by
  have he (t) : radial B a r w t a = 2 * (w*height r/r) := by
    rw [radial_eq B a hr hu,B.center,B.center_h,mul_zero,mul_zero,neg_zero,zero_add,zero_add,
      mul_one,mul_one,mul_div_mul_right _ _ (R.ne t)]
    simp
  simp_rw [he]
  refine ⟨integrable_const _,?_⟩
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [← height_sq hr.le hu.le,circumference]
  field_simp

theorem exterior_flux (x : X) (hx : r < d a x) :
    Integrable (fun t ↦ radial B a r w t x) ν ∧
    circumference r w * (∫ t, radial B a r w t x ∂ν) = 0-r^2 := by
  have hb : ‖(r:ℂ)*h d a x‖ < ‖-(height r * B.v a x)‖ := by
    rw [norm_neg,norm_mul,norm_mul,B.norm,Axes.h_norm,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_nonneg (height_nn _),
      mul_comm r,mul_comm (height r)]
    exact inside hr.le hx (B.area.unit _ _)
  have hz : B.v a x ≠ 0 := norm_pos_iff.mp (by rw [B.norm]; exact hr.trans hx)
  obtain ⟨hi,he⟩ := R.real_ratio hb ((w:ℂ)*r*B.v a x) (w*height r*h d a x)
  simp_rw [radial_eq B a hr hu]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,div_neg,mul_div_mul_right _ _ hz]
  simp only [neg_re,← ofReal_mul,← ofReal_div,ofReal_re,circumference]
  have hc := height_pos hr.le hu
  field_simp
  ring

end Laughlin.Sphere
