import Laughlin.BallProject
import Laughlin.HaarAngle

/-! # An explicit round probability space and its regular sphere charts -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r t : ℝ} (A : Turn) {p : V} (x : Point)
open scoped ENNReal

theorem ratio_sq (hp : 0 < size p) :
    ‖(send p).val true‖^2 = ‖p.1‖^2 / size p := by
  rw [send,pt_val (unit_norm hp),Pi.smul_apply,smul_eq_mul,norm_mul,phase_unit (unit_norm hp),
    one_mul,unit,Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_of_nonneg
    (sqrt_nonneg _),mul_pow,inv_pow,sq_sqrt hp.le,← div_eq_inv_mul]
  rfl

theorem cap_eq (hr : 0 < r) :
    send ⁻¹' {x | ‖x.val true‖ ≤ r} =ᵐ[uniform] cone r := by
  filter_upwards [typical] with p hp
  apply propext
  change ‖(send p).val true‖ ≤ r ↔ size p ≤ 1 ∧ ‖p.1‖^2 ≤ r^2 * size p
  rw [← sq_le_sq₀ (norm_nonneg _) hr.le,ratio_sq hp.1,div_le_iff₀ hp.1,and_iff_right hp.2]

theorem round : Round law where
  preserve := preserve
  area r hr hu := by
    rw [measureReal_def,law,Measure.map_apply send_meas (measurableSet_le
      (component true).norm measurable_const),measure_congr (cap_eq hr),fraction hr hu,
      ENNReal.toReal_ofReal (sq_nonneg _)]

/-- An angular parameter is auxiliary. The projective space and law are fixed. -/
theorem realize : ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : Measure Θ),
    IsProbabilityMeasure ν ∧ ∃ R : Sphere.Angle ν,
      ∃ B : Sphere.Axes law chord R, Sphere.Regular B := by
  obtain ⟨Θ,m,ν,h,⟨R⟩⟩ := Sphere.turn
  exact ⟨Θ,m,ν,h,R,round.axes R,round.regular R⟩

end Laughlin.Occupied.Globe
