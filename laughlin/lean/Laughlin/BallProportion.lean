import Laughlin.BallSlices

/-! # A half-chord cap cuts out exactly the fraction r² of the ball -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Metric
open scoped ENNReal
variable {r s t a b : ℝ} {v w z : ℂ}

theorem square_dilation (hr : 0 < r) :
    Measure.map (fun w : ℂ ↦ r⁻¹ • w) volume = ENNReal.ofReal (r^2) • volume := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,Measure.addHaar_preimage_smul _
    (inv_ne_zero hr.ne'),Complex.finrank_real_complex,inv_pow,inv_inv,
    abs_of_nonneg (sq_nonneg _),Measure.smul_apply,smul_eq_mul]

theorem scale_volume (hr : 0 < r) : Measure.map (dilate r⁻¹) vol = ENNReal.ofReal (r^2) • vol := by
  rw [dilate,vol,← Measure.map_prod_map _ _ (by fun_prop) measurable_id,square_dilation hr,
    Measure.map_id,Measure.prod_smul_left]

theorem cap_volume (hr : 0 < r) (hu : r ≤ 1) :
    vol (cone r) = ENNReal.ofReal (r^2) * vol ball4 := by
  have he : dilate r⁻¹ ⁻¹' (dilate r ⁻¹' cone r) = cone r := by
    ext x
    change (r • r⁻¹ • x.1,x.2) ∈ cone r ↔ x ∈ cone r
    rw [smul_inv_smul₀ hr.ne']
  rw [← cone_same_volume hr hu]
  conv_lhs => rw [← he]
  have hm := (measurable_dilate r) (measurable_cone r)
  rw [← Measure.map_apply (measurable_dilate r⁻¹) hm,scale_volume hr,
    Measure.smul_apply,smul_eq_mul]

end Laughlin.Occupied.Globe
