import Laughlin.GlobeGauge

/-! # A Borel section of the complex projective line -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}

abbrev Point := {r : Pair // br r r = 1 ∧ phase r = 1}

def pole : Point := ⟨left,by simp [Transport.Orbital.inner,phase,pivot,Turn.left,pair]⟩

def pt (r : Pair) : Point :=
  if h : br r r = 1 then
    ⟨phase r • r,normalized h (phase_unit h),by rw [phase_mul (phase_unit h),unit_conj (phase_unit h)]⟩
  else pole

theorem pt_val (hr : br r r = 1) : (pt r).val = phase r • r := by rw [pt,dif_pos hr]

theorem pt_of_point (x : Point) : pt x.val = x := by
  apply Subtype.ext
  rw [pt_val x.property.1,x.property.2,one_smul]

theorem pt_scalar (hr : br r r = 1) (hc : ‖c‖ = 1) : pt (c • r) = pt r := by
  apply Subtype.ext
  rw [pt_val (normalized hr hc),pt_val hr,phase_mul hc,smul_smul,
    mul_right_comm (conj c),unit_conj hc,one_mul]

theorem pt_first (hr : br r r = 1) : (pt r).val false = (‖r false‖:ℂ) := by
  rw [pt_val hr,Pi.smul_apply,smul_eq_mul,north]

theorem fixed_first {t : ℝ} (ht : 0 < t) (hr : br r r = 1) (h : r false = t) :
    (pt r).val = r := by rw [pt_val hr,phase_first ht h,one_smul]

theorem measurable_pt : Measurable pt := by
  have he : Measurable (fun r : Pair ↦ br r r) := by
    simp only [Transport.Orbital.inner]
    fun_prop
  apply Measurable.subtype_mk
  have hh : (fun r ↦ (pt r).val) =
      fun r ↦ if br r r = 1 then phase r • r else pole.val := by
    funext r
    by_cases h : br r r = 1 <;> simp [pt,h]
  change Measurable (fun r ↦ (pt r).val)
  rw [hh]
  exact Measurable.ite (measurableSet_eq_fun he measurable_const)
    (measurable_phase.smul measurable_id) measurable_const

end Laughlin.Occupied.Globe
