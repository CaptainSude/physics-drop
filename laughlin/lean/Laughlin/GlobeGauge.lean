import Laughlin.TurnRotor

/-! # Fixing the spinor phase measurably, including the south pole -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}

def pivot (r : Pair) := if r false = 0 then r true else r false
def phase (r : Pair) := conj (pivot r) / (↑‖pivot r‖ : ℂ)

theorem pivot_ne (h : br r r = 1) : pivot r ≠ 0 := by
  by_cases hr : r false = 0
  · rw [pivot,if_pos hr]
    intro hz
    simp [Transport.Orbital.inner,hr,hz] at h
  rw [pivot,if_neg hr]
  exact hr

theorem phase_unit (h : br r r = 1) : ‖phase r‖ = 1 := by
  rw [phase,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (pivot_ne h))]

theorem phase_mul (hc : ‖c‖ = 1) (r : Pair) : phase (c • r) = conj c * phase r := by
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  have he : pivot (c • r) = c * pivot r := by simp [pivot,hn,mul_ite]
  rw [phase,he,norm_mul,hc,one_mul,map_mul,phase,mul_div_assoc]

theorem pivot_real (r : Pair) : phase r * pivot r = (‖pivot r‖:ℂ) := by
  rw [phase,div_mul_eq_mul_div,mul_comm (conj _) _,Complex.mul_conj,← Complex.sq_norm,
    Complex.ofReal_pow,sq,mul_self_div_self]

theorem north (r : Pair) : phase r * r false = (‖r false‖:ℂ) := by
  by_cases h : r false = 0
  · simp [h]
  simpa only [pivot,if_neg h] using pivot_real r

theorem phase_first {r : Pair} {t : ℝ} (ht : 0 < t) (h : r false = t) : phase r = 1 := by
  have he := north r
  rw [h,Complex.norm_of_nonneg ht.le] at he
  exact (mul_eq_right₀ (Complex.ofReal_ne_zero.mpr ht.ne')).mp he

theorem normalized (h : br r r = 1) (hc : ‖c‖ = 1) : br (c • r) (c • r) = 1 := by
  rw [Turn.first,Turn.second,h,mul_one,unit_conj hc]

theorem measurable_phase : Measurable phase := by
  have hp : Measurable pivot := by
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply false) measurable_const)
      (measurable_pi_apply true) (measurable_pi_apply false)
  exact (Complex.continuous_conj.measurable.comp hp).div (Complex.continuous_ofReal.measurable.comp hp.norm)

end Laughlin.Occupied.Globe
