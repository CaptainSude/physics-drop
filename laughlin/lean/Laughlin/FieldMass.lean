import Laughlin.TailArea

/-! # Integrating the directional Green kernel through its pole -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Set Filter Tracer Tracer.Plasma
open scoped ENNReal
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {ℓ : ℝ} {z : X} {k : X → ℝ} {n : ℕ}

namespace Field
variable (H : Field B ℓ z k) (U : Units n ℓ)
include H U

theorem majorant (x : X) : |k x| ≤ 2 + 2 * invCap d z ℓ x := by
  have hl := U.pos
  apply (H.bound x).trans
  rw [mul_div_assoc]
  rcases ((B.area.area z).nn x).eq_or_lt with he|hx
  · rw [← he,div_zero]; linarith [invCap_nn (d := d) z hl x]
  rcases lt_or_ge (d z x) ℓ with hx'|hx'
  · rw [invCap_inside B.area hx hx']; linarith
  linarith only [div_le_one_of_le₀ hx' hx.le,invCap_nn (d := d) z hl x]

theorem point (x : X) (hx : ℓ ≤ d z x) : |k x| ≤ 2 := by
  apply (H.bound x).trans
  rw [div_le_iff₀ (U.pos.trans_le hx)]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

variable [IsProbabilityMeasure μ]

omit H U in
theorem central (B : Axes μ d R) (U : Units n ℓ) (z : X) :
    (∫ x, invCap d z ℓ x ∂volumeN μ n) = 2 := by
  rw [volumeN,integral_smul_measure,invCap_integral B.area z U.pos U.atMost,
    ENNReal.toReal_natCast,smul_eq_mul,mul_left_comm,U.relation,mul_one]

omit U in
theorem int (n : ℕ) : Integrable k (volumeN μ n) :=
  H.integrable.smul_measure (ENNReal.natCast_ne_top n)

theorem weighted (S : Set X) {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ 1) :
    (∫ x in S, |k x| * f x ∂volumeN μ n) ≤
      2 * (∫ x, f x ∂volumeN μ n) + 4 := by
  have hi : Integrable f (volumeN μ n) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]; exact hb x)
  have h₁ : Integrable (fun x ↦ |k x| * f x) (volumeN μ n) := by
    simp_rw [mul_comm |k _|]
    exact weighted_integrable (H.int n).abs hf ⟨1,fun x ↦ by rw [abs_of_nonneg (hn x)]; exact hb x⟩
  have h₂ : Integrable (invCap d z ℓ) (volumeN μ n) :=
    (invCap_int B.area z ℓ).smul_measure (ENNReal.natCast_ne_top n)
  apply (setIntegral_le_integral h₁
    (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (hn x))).trans
  apply (integral_mono h₁ ((hi.const_mul 2).add (h₂.const_mul 2)) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul 2) (h₂.const_mul 2),integral_const_mul,integral_const_mul,
      central B U]
    norm_num
  intro x
  apply (mul_le_mul_of_nonneg_right (H.majorant U x) (hn x)).trans
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (invCap_nn z U.pos x)) (hb _))

theorem local_mass {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (a : X) :
    (∫ x in cap d a r, |k x| ∂volumeN μ n) ≤ 2*(r/ℓ)^2+4 := by
  have hm := cap_meas B.area a r
  let f := (cap d a r).indicator (fun _ ↦ (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hm
  have hh := H.weighted U (cap d a r) hf (indicator_nonneg (fun _ _ ↦ zero_le_one))
    (fun x ↦ by unfold f; rw [indicator]; split <;> norm_num)
  have he : (∫ x in cap d a r, |k x| * f x ∂volumeN μ n) =
      (∫ x in cap d a r, |k x| ∂volumeN μ n) := by
    apply setIntegral_congr_fun hm
    intro x hx; dsimp only; rw [show f x = 1 from indicator_of_mem hx _,mul_one]
  rw [he,show f = _ from rfl,integral_indicator hm,setIntegral_const,smul_eq_mul,
    cap_area B.area U a hr hu,mul_one] at hh
  exact hh

end Field
end Laughlin.Sphere
