import Laughlin.ComputedConnection
import Laughlin.Roots

/-!
# A mean-value identity for a rotating spinor

The only angular input is invariance under multiplication by unit
complex numbers. The negative-frequency version follows by replacing
the phase function by its inverse.
-/
noncomputable section
namespace Laughlin.Sphere
open Tracer Complex MeasureTheory Filter
open scoped Topology

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}

structure Angle (ν : Measure Θ) where
  p : Θ → ℂ
  meas : Measurable p
  unit : ∀ t, ‖p t‖ = 1
  spin : ∀ z : ℂ, ‖z‖ = 1 → ∃ e : Θ ≃ᵐ Θ, MeasurePreserving e ν ν ∧ ∀ t, p (e t) = z * p t

namespace Angle
variable (R : Angle ν)

def reverse : Angle ν where
  p t := (R.p t)⁻¹
  meas := R.meas.inv
  unit t := by rw [norm_inv,R.unit,inv_one]
  spin z hz := by
    obtain ⟨e,he,h⟩ := R.spin z⁻¹ (by rw [norm_inv,hz,inv_one])
    exact ⟨e,he,fun t ↦ by rw [h,mul_inv,inv_inv]⟩

theorem ne (t : Θ) : R.p t ≠ 0 := norm_pos_iff.mp (by rw [R.unit]; norm_num)

theorem moment {j : ℕ} (hj : 0 < j) : (∫ t, R.p t^j ∂ν) = 0 := by
  obtain ⟨e,he,h⟩ := R.spin (root j) (root_norm _)
  have hh := he.integral_comp' (fun t ↦ R.p t^j)
  simp only [h,mul_pow,integral_const_mul] at hh
  by_contra hn
  exact root_period hj le_rfl ((mul_eq_right₀ hn).mp hh)

variable {a b : ℂ} (h : ‖b‖ < ‖a‖)
include h

omit h in
theorem lower (t : Θ) : ‖a‖-‖b‖ ≤ ‖a+b*R.p t‖ := by
  have he := norm_sub_norm_le a (-(b*R.p t))
  rwa [norm_neg,norm_mul,R.unit,mul_one,sub_neg_eq_add] at he

theorem denom (t : Θ) : a+b*R.p t ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr h).trans_le (R.lower (a := a) (b := b) t))

omit h in
def piece (a b : ℂ) (j : ℕ) (t : Θ) := R.p t^j / (a + b*R.p t)

theorem bound (j : ℕ) (t : Θ) : ‖R.piece a b j t‖ ≤ 1/(‖a‖-‖b‖) := by
  rw [piece,norm_div,norm_pow,R.unit,one_pow]
  exact one_div_le_one_div_of_le (sub_pos.mpr h) (R.lower (a := a) (b := b) t)

variable [IsProbabilityMeasure ν]

theorem integrable (j : ℕ) : Integrable (R.piece a b j) ν :=
  Integrable.of_bound ((R.meas.pow_const j).div
    (measurable_const.add (measurable_const.mul R.meas))).aestronglyMeasurable _
    (Eventually.of_forall (R.bound h j))

theorem recurrence (j : ℕ) :
    a * (∫ t, R.piece a b j t ∂ν) + b * (∫ t, R.piece a b (j+1) t ∂ν) =
      ∫ t, R.p t^j ∂ν := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((R.integrable h j).const_mul a)
    ((R.integrable h _).const_mul b)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only [piece]
  have := R.denom h t
  rw [pow_succ]; field_simp

theorem zero (j : ℕ) (hj : 0 < j) :
    (∫ t, R.piece a b j t ∂ν) = 0 := by
  let m (i : ℕ) := ∫ t, R.piece a b i t ∂ν
  have ha := (norm_nonneg b).trans_lt h
  have hne := norm_pos_iff.mp ha
  have e (i : ℕ) (hi : 0 < i) : m i = (-b/a)*m (i+1) := by
    have he := R.recurrence h i
    rw [R.moment hi] at he
    rw [div_mul_eq_mul_div,eq_div_iff hne,mul_comm,neg_mul]
    exact eq_neg_of_add_eq_zero_left he
  have eqn (k : ℕ) : m j = (-b/a)^k * m (j+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih,e (j+k) (by omega),pow_succ,mul_assoc,Nat.add_assoc]
  have hn : ‖-b/a‖ < 1 := by rw [norm_div,norm_neg]; exact (div_lt_one ha).mpr h
  have hu (k) : ‖m j‖ ≤ ‖-b/a‖^k * (1/(‖a‖-‖b‖)) := by
    rw [eqn k,norm_mul,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (R.integrable h _).norm (integrable_const _) (R.bound h _)).trans_eq
        (by simp))
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hn).mul_const (1/(‖a‖-‖b‖))
  rw [zero_mul] at hl
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hl hu)

end Angle
end Laughlin.Sphere
