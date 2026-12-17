import Laughlin.TiltEstimate

/-! # Using two-sided bounds for regularized linear statistics

For each regularized potential the quoted logarithmic moment estimate
is used at two fixed parameters, of opposite signs.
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

structure TwoSided (μ : Measure Ω) (t M : ℝ) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  pos : Integrable (fun x ↦ exp (t*f x)) μ
  neg : Integrable (fun x ↦ exp (-(t*f x))) μ
  plus : (∫ x, exp (t*f x) ∂μ) ≤ M
  minus : (∫ x, exp (-(t*f x)) ∂μ) ≤ M

structure Envelope (μ : Measure Ω) (M : ℝ) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  int : Integrable (fun x ↦ exp (f x)) μ
  bound : (∫ x, exp (f x) ∂μ) ≤ M

omit [IsProbabilityMeasure μ]
theorem Envelope.mono (H : Envelope μ M f) (hg : Measurable g) (h : ∀ x, g x ≤ f x) :
    Envelope μ M g := by
  have hi : Integrable (fun x ↦ exp (g x)) μ :=
    H.int.mono' hg.exp.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (h x))
  exact ⟨hg,hi,(integral_mono hi H.int (fun x ↦ exp_le_exp.mpr (h x))).trans H.bound⟩

theorem Envelope.either (H : Envelope μ a f) (J : Envelope μ b g) (hm : Measurable h)
    (he : ∀ x, h x ≤ f x ∨ h x ≤ g x) : Envelope μ (a+b) h := by
  have hi (x) : exp (h x) ≤ exp (f x) + exp (g x) := by
    rcases he x with e|e
    · exact (exp_le_exp.mpr e).trans (le_add_of_nonneg_right (exp_pos _).le)
    exact (exp_le_exp.mpr e).trans (le_add_of_nonneg_left (exp_pos _).le)
  have hu : Integrable (fun x ↦ exp (h x)) μ :=
    (H.int.add J.int).mono' hm.exp.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact hi x)
  refine ⟨hm,hu,(integral_mono hu (H.int.add J.int) hi).trans ?_⟩
  simp only [Pi.add_apply,integral_add H.int J.int]
  exact add_le_add H.bound J.bound

theorem TwoSided.absolute (H : TwoSided μ t M f) :
    Envelope μ (M+M) (fun x ↦ t*|f x|) := by
  have hp : Envelope μ M (fun x ↦ t*f x) :=
    ⟨measurable_const.mul H.meas,H.pos,H.plus⟩
  have hn : Envelope μ M (fun x ↦ -(t*f x)) :=
    ⟨hp.meas.neg,H.neg,H.minus⟩
  apply hp.either hn (measurable_const.mul (continuous_abs.measurable.comp H.meas))
  intro x
  simp only [Function.comp_apply]
  rcases le_total 0 (f x) with he|he
  · exact Or.inl (by rw [abs_of_nonneg he])
  exact Or.inr (by rw [abs_of_nonpos he,mul_neg])

theorem TwoSided.join (H : TwoSided μ (2*t) M f) (J : TwoSided μ (2*t) M g) (ht : 0 ≤ t) :
    Envelope μ ((M+M)+(M+M)) (fun x ↦ t * |f x + g x|) := by
  apply H.absolute.either J.absolute
    (measurable_const.mul (continuous_abs.measurable.comp (H.meas.add J.meas)))
  intro x
  simp only [Function.comp_apply]
  have he := mul_le_mul_of_nonneg_left (abs_add_le (f x) (g x)) ht
  rcases le_total |f x| |g x| with h|h
  · exact Or.inr (by linarith only [he,mul_le_mul_of_nonneg_left h ht])
  exact Or.inl (by linarith only [he,mul_le_mul_of_nonneg_left h ht])

end Laughlin.Swap

