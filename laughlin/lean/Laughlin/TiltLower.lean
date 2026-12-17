import Laughlin.TiltList

/-! # A lower count estimate for the tilted gas

The difference of two radial smoothings of the logarithm is a bounded
function supported in the larger disc. We apply the exponential moment
bound to this difference. No large-deviation theorem for the tilted gas
is needed.
-/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

namespace Insertion
variable (P : Insertion μ M) (Q : Insertion ν M)

omit [IsProbabilityMeasure μ] in
theorem tilted (H : Envelope μ M (fun x ↦ 2*(r-f x))) :
    Integrable (fun x ↦ exp (r-f x)*P.weight x) μ ∧
    (∫ x, exp (r-f x)*P.weight x ∂μ) ≤ 2*M^2 := by
  have hm := zero_le_one.trans P.large
  have h₁ : Envelope μ M (fun x ↦ 2*|P.smooth x|) :=
    ⟨measurable_const.mul (continuous_abs.measurable.comp P.smooth_moment.1),
      P.smooth_moment.2.1,P.smooth_moment.2.2⟩
  have hh : Measurable (fun x ↦ r-f x) := by
    simpa only [show ∀ x : ℝ, 2*x/2 = x by intro; ring] using H.meas.div_const 2
  have hu : Envelope μ (M+M) (fun x ↦ (r-f x) + P.smooth x) := by
    apply H.either h₁ (hh.add P.smooth_moment.1)
    intro x
    rcases le_total (P.smooth x) (r-f x) with h|h
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith only [h,le_abs_self (P.smooth x)])
  have h (x) : ‖exp (r-f x)*P.weight x‖ ≤ M*exp ((r-f x)+P.smooth x) := by
    rw [weight,mul_left_comm,← exp_add,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (P.core_bound x) (exp_pos _).le
  have hi : Integrable (fun x ↦ exp (r-f x)*P.weight x) μ :=
    (hu.int.const_mul M).mono'
      (hh.exp.mul (P.core_meas.mul P.smooth_moment.1.exp)).aestronglyMeasurable
      (Eventually.of_forall h)
  refine ⟨hi,(le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hu.int.const_mul M) (Eventually.of_forall h)).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hu.bound hm).trans_eq (by ring)

theorem count (H : Envelope μ M (fun x ↦ 2*(r-f x))) (ht : Integrable (fun x ↦ f x*P.weight x) μ)
    (hc : 2*M^4 ≤ exp c) : r-c ≤ P.read f := by
  have hp := P.positive
  obtain ⟨hi,hu⟩ := P.tilted H
  have h₁ : 2*M^2 ≤ exp c*P.mass := by
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ 2*M^2) P.lower).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc hp.le)
    exact le_of_eq (by ring)
  let D x := (r-c+1)*P.weight x - f x*P.weight x
  have hd : Integrable D μ := (P.integrable.const_mul _).sub ht
  have hh : (fun x ↦ exp c*D x) ≤ᵐ[μ] (fun x ↦ exp (r-f x)*P.weight x) := by
    filter_upwards [P.core_log] with x hx
    have hn : 0 ≤ P.weight x := by rw [weight,← hx]; positivity
    have he : exp c * (r-c+1-f x) ≤ exp (r-f x) := by
      rw [show r-c+1-f x = r-f x-c+1 by ring]
      exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
        (by rw [← exp_add,add_sub_cancel])
    unfold D
    rw [← sub_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hn
  have hj := (integral_mono_ae (hd.const_mul _) hi hh).trans (hu.trans h₁)
  rw [integral_const_mul] at hj
  have hx := le_of_mul_le_mul_left hj (exp_pos c)
  unfold D at hx
  rw [integral_sub (P.integrable.const_mul _) ht,integral_const_mul] at hx
  rw [read,le_div_iff₀ hp]
  unfold mass at *
  linarith only [hx]

end Insertion
end Laughlin.Swap

