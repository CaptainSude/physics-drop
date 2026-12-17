import Laughlin.BallProportion

/-! # Normalized volume on the unit ball of two complex coordinates -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Metric
open scoped ENNReal
variable {r s t a b : ℝ} {v w z : ℂ}

theorem compact_ball4 : IsCompact ball4 := by
  refine (isCompact_closedBall (0:V) 1).of_isClosed_subset
    (isClosed_le continuous_size continuous_const) ?_
  intro p hp
  change ‖p.2‖^2 + ‖p.1‖^2 ≤ 1 at hp
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (by nlinarith only [hp,sq_nonneg ‖p.2‖]) (by nlinarith only [hp,sq_nonneg ‖p.1‖])

theorem open_ball4 : (interior ball4).Nonempty := by
  have h : {p : V | size p < 1} ⊆ interior ball4 :=
    interior_maximal (fun p h ↦ (show size p < 1 from h).le) (isOpen_lt continuous_size continuous_const)
  exact ⟨0,h (by simp [size])⟩

def body : TopologicalSpace.PositiveCompacts V := ⟨⟨ball4,compact_ball4⟩,open_ball4⟩

theorem full_ne : vol ball4 ≠ 0 :=
  ((isOpen_interior.measure_pos vol open_ball4).trans_le (measure_mono interior_subset)).ne'

theorem full_finite : vol ball4 ≠ ∞ := compact_ball4.measure_ne_top

def uniform := (vol ball4)⁻¹ • vol.restrict ball4

instance : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel full_ne full_finite]

theorem fraction (hr : 0 < r) (hu : r ≤ 1) : uniform (cone r) = ENNReal.ofReal (r^2) := by
  have hi : cone r ⊆ ball4 := fun _ h ↦ h.1
  rw [uniform,Measure.smul_apply,Measure.restrict_apply (measurable_cone _),
    Set.inter_eq_self_of_subset_left hi,cap_volume hr hu,smul_eq_mul,mul_left_comm,
    ENNReal.inv_mul_cancel full_ne full_finite,mul_one]

end Laughlin.Occupied.Globe
