import Laughlin.BallAnnulus

/-! # Sections of the cone above the spherical cap -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Metric
open scoped ENNReal
variable {r s t a b : ℝ} {v w z : ℂ}

/-- In these product coordinates the second spinor entry comes first. -/
abbrev V := ℂ × ℂ
abbrev vol : Measure V := (volume : Measure ℂ).prod (volume : Measure ℂ)
def size (p : V) := ‖p.2‖^2 + ‖p.1‖^2
def ball4 := {p : V | size p ≤ 1}
def cone (r : ℝ) := {p : V | size p ≤ 1 ∧ ‖p.1‖^2 ≤ r^2 * size p}
def dilate (r : ℝ) := Prod.map (fun w : ℂ ↦ r • w) (id : ℂ → ℂ)

theorem continuous_size : Continuous size := by unfold size; fun_prop

theorem measurable_ball4 : MeasurableSet ball4 :=
  measurableSet_le continuous_size.measurable measurable_const

theorem measurable_cone (r : ℝ) : MeasurableSet (cone r) :=
  measurable_ball4.inter (measurableSet_le (measurable_fst.norm.pow_const 2)
    (measurable_const.mul continuous_size.measurable))

theorem measurable_dilate (r : ℝ) : Measurable (dilate r) := by unfold dilate; fun_prop

theorem section_ball (w : ℂ) :
    Prod.mk w ⁻¹' ball4 = slice 0 (1-‖w‖^2) := by
  ext z
  change ‖z‖^2 + ‖w‖^2 ≤ 1 ↔ 0 ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ 1-‖w‖^2
  rw [and_iff_right (sq_nonneg _),le_sub_iff_add_le]

theorem section_cone (hr : 0 < r) (w : ℂ) :
    Prod.mk w ⁻¹' (dilate r ⁻¹' cone r) = slice ((1-r^2)*‖w‖^2) (1-r^2*‖w‖^2) := by
  ext z
  change (‖z‖^2 + ‖r • w‖^2 ≤ 1 ∧ ‖r • w‖^2 ≤ r^2 * (‖z‖^2 + ‖r • w‖^2)) ↔
    (1-r^2)*‖w‖^2 ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ 1-r^2*‖w‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,
    mul_le_mul_iff_right₀ (pow_pos hr _),le_sub_iff_add_le,sub_mul,one_mul,
    sub_le_iff_le_add,and_comm]

theorem cone_same_volume (hr : 0 < r) (hu : r ≤ 1) :
    vol (dilate r ⁻¹' cone r) = vol ball4 := by
  rw [Measure.prod_apply ((measurable_dilate r) (measurable_cone r)),Measure.prod_apply measurable_ball4]
  apply lintegral_congr
  intro w
  rw [section_cone hr,section_ball,slice_area (mul_nonneg
    (sub_nonneg.mpr (pow_le_one₀ hr.le hu)) (sq_nonneg _)),slice_area le_rfl,
    sub_zero,sub_mul,one_mul,sub_sub_sub_cancel_right]

end Laughlin.Occupied.Globe
