import Laughlin.RadialChange

/-! # Stereographic coordinates in a given spin frame -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}

def normFactor (z : ℂ) := √(1+‖z‖^2)
def project (B : Axes μ d R) (a : X) (z : ℂ) :=
  if z = 0 then a else B.ring a (‖z‖/normFactor z) (z/(‖z‖:ℂ))

namespace Stereo

theorem positive (z : ℂ) : 0 < normFactor z := sqrt_pos.mpr (by positivity)
theorem power (z : ℂ) : normFactor z ^ 2 = 1+‖z‖^2 := sq_sqrt (by positivity)

theorem inside (z : ℂ) : ‖z‖ / normFactor z < 1 :=
  (div_lt_one (positive _)).mpr (by nlinarith only [power z,positive z])

theorem coordinates (B : Axes μ d R) (a : X) (z : ℂ) :
    d a (project B a z) = ‖z‖ / normFactor z ∧
      B.v a (project B a z) = z / (normFactor z:ℂ) := by
  by_cases e : z = 0
  · simp [e,project,B.area.self]
  have hp := norm_pos_iff.mpr e
  have hs := div_pos hp (positive z)
  have hu : ‖z/(‖z‖:ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,norm_of_nonneg hp.le,div_self hp.ne']
  rw [project,if_neg e,B.level _ _ hs (inside _) _ hu,B.param _ _ hs (inside _) _ hu,
    Complex.ofReal_div]
  refine ⟨rfl,?_⟩
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hn]

theorem first (B : Axes μ d R) (a : X) (z : ℂ) :
    h d a (project B a z) = ((normFactor z:ℂ))⁻¹ := by
  rw [h,(coordinates B a z).1,← Complex.ofReal_inv]
  apply congrArg Complex.ofReal
  have h₀ := positive z
  apply (sq_eq_sq₀ (height_nn _) (by positivity)).mp
  rw [height_sq (by positivity) (inside z).le,div_pow,inv_pow,power]
  field_simp
  ring

theorem dist (B : Axes μ d R) (a : X) (z w : ℂ) :
    d (project B a z) (project B a w) = ‖z-w‖ / (normFactor z * normFactor w) := by
  rw [← B.det a,wedge,(coordinates ..).2,(coordinates ..).2,first,first,
    mul_comm _ (w / (normFactor w:ℂ)),← div_eq_mul_inv,← div_eq_mul_inv]
  have he : z / (normFactor z:ℂ) / (normFactor w:ℂ) -
      w / (normFactor w:ℂ) / (normFactor z:ℂ) =
      (z-w)/((normFactor z:ℂ)*(normFactor w:ℂ)) := by
    rw [div_div,div_div,mul_comm (normFactor w:ℂ),sub_div]
  rw [he,norm_div,norm_mul,Complex.norm_of_nonneg (positive _).le,
    Complex.norm_of_nonneg (positive _).le]

theorem measurable (D : Regular B) (a : X) : Measurable (project B a) := by
  have hm : Measurable (fun z : ℂ ↦ normFactor z) :=
    (measurable_const.add (measurable_id.norm.pow_const 2)).sqrt
  exact Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const
    ((D.ring a).comp ((measurable_id.norm.div hm).prodMk
      (measurable_id.div measurable_id.norm.complex_ofReal)))

end Stereo
end Laughlin.Sphere
