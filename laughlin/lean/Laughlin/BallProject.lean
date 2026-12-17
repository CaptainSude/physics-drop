import Laughlin.BallSpin

/-! # Projecting the rotation-invariant ball to pure spinors -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r t : ℝ} (A : Turn) {p : V} (x : Point)
open scoped ENNReal

theorem pos (hp : p ≠ 0) : 0 < size p := by
  by_contra! h
  unfold size at h
  apply hp
  have h₁ : ‖p.1‖ = 0 := by nlinarith only [h,sq_nonneg ‖p.2‖]
  have h₂ : ‖p.2‖ = 0 := by nlinarith only [h,sq_nonneg ‖p.1‖]
  exact Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂)

theorem typical : ∀ᵐ p ∂uniform, 0 < size p ∧ size p ≤ 1 := by
  have he : ∀ᵐ p ∂(vol.restrict ball4), p ≠ 0 := by
    rw [ae_iff]
    simp
  have hm : ∀ᵐ p ∂(vol.restrict ball4), 0 < size p ∧ size p ≤ 1 := by
    filter_upwards [he,ae_restrict_mem measurable_ball4] with p hp h
    exact ⟨pos hp,h⟩
  rw [ae_iff] at *
  rw [uniform,Measure.smul_apply,hm,smul_zero]

def unit (p : V) := (↑(√(size p)):ℂ)⁻¹ • coords p

theorem unit_norm (hp : 0 < size p) : br (unit p) (unit p) = 1 := by
  rw [unit,Turn.first,Turn.second,coords_sq,map_inv₀,Complex.conj_ofReal,← mul_assoc,
    ← mul_inv,← sq,← Complex.ofReal_pow,sq_sqrt hp.le,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem unit_meas : Measurable unit :=
  (Complex.continuous_ofReal.measurable.comp continuous_size.measurable.sqrt).inv.smul
    coords.toContinuousLinearEquiv.continuous.measurable

def send (p : V) := pt (unit p)

theorem send_meas : Measurable send := measurable_pt.comp unit_meas

theorem project_map (hp : 0 < size p) : act A (send p) = send (mapV A p) := by
  rw [send,act_pt A (unit_norm hp),send,unit,unit,size_map,coords_map,map_smul]

def law : Measure Point := uniform.map send
instance : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map send_meas.aemeasurable

theorem preserve : MeasurePreserving (act A) law law := by
  refine ⟨measurable_act _,?_⟩
  rw [law,Measure.map_map (measurable_act _) send_meas]
  have he : act A ∘ send =ᵐ[uniform] send ∘ mapV A := by
    filter_upwards [typical] with p hp
    exact project_map A hp.1
  rw [Measure.map_congr he,← Measure.map_map send_meas (map_meas A),(map_uniform A).map_eq]

end Laughlin.Occupied.Globe
