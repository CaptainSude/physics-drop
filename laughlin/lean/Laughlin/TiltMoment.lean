import Laughlin.SwapBound

/-! # Exponential moments of the regularized potential -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

def Moment (μ : Measure Ω) (M : ℝ) (f : Ω → ℝ) :=
  Measurable f ∧ Integrable (fun x ↦ exp (2*|f x|)) μ ∧ (∫ x, exp (2*|f x|) ∂μ) ≤ M

theorem jensen (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ᵐ x ∂μ, exp (f x) = g x) :
    exp (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  let t := ∫ x, f x ∂μ
  have ht : (fun x ↦ (f x-t+1) * exp t) ≤ᵐ[μ] g := by
    filter_upwards [he] with x hx
    rw [← hx]
    exact (mul_le_mul_of_nonneg_right (add_one_le_exp (f x-t))
      (exp_pos t).le).trans_eq (by rw [← exp_add,sub_add_cancel])
  have hi : Integrable (fun x ↦ f x-t) μ := hf.sub (integrable_const _)
  have h := integral_mono_ae ((hi.add (integrable_const 1)).mul_const _) hg ht
  simp only [Pi.add_apply] at h
  rw [integral_mul_const,integral_add hi (integrable_const 1),integral_sub hf (integrable_const t),
    integral_const,integral_const] at h
  simpa [t,Measure.real] using h

namespace Moment
variable (H : Moment μ M f)
include H

omit [IsProbabilityMeasure μ] in
theorem integrable : Integrable f μ :=
  H.2.1.mono' H.1.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; linarith only [abs_nonneg (f x),add_one_le_exp (2*|f x|)])

theorem lower : exp (-(∫ x, f x ∂μ)) ≤ M := by
  have h (x) : exp (-f x) ≤ exp (2*|f x|) :=
    exp_le_exp.mpr (by linarith only [neg_le_abs (f x),abs_nonneg (f x)])
  have hi : Integrable (fun x ↦ exp (-f x)) μ :=
    H.2.1.mono' H.1.neg.exp.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact h x)
  have hj := jensen (f := fun x ↦ -f x) H.integrable.neg hi (Eventually.of_forall fun _ ↦ rfl)
  rw [integral_neg] at hj
  exact hj.trans ((integral_mono hi H.2.1 h).trans H.2.2)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem copies [SFinite μ] [SFinite ν] (G : Moment ν M g) :
    Moment (μ.prod ν) (M^2) (fun x ↦ f x.1 + g x.2) := by
  have hm : Measurable (fun x : Ω × Ω ↦ f x.1 + g x.2) :=
    (H.1.comp measurable_fst).add (G.1.comp measurable_snd)
  have hh (x : Ω × Ω) :
      exp (2*|f x.1 + g x.2|) ≤ exp (2*|f x.1|) * exp (2*|g x.2|) := by
    rw [← exp_add,← mul_add]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num))
  have ht := H.2.1.mul_prod G.2.1
  have hi : Integrable (fun x : Ω × Ω ↦ exp (2*|f x.1 + g x.2|)) (μ.prod ν) :=
    ht.mono' (measurable_const.mul (continuous_abs.measurable.comp hm)).exp.aestronglyMeasurable (Eventually.of_forall
      fun x ↦ by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact hh x)
  refine ⟨hm,hi,(integral_mono hi ht hh).trans ?_⟩
  rw [integral_prod_mul (fun z ↦ exp (2*|f z|)) (fun z ↦ exp (2*|g z|)),sq]
  exact mul_le_mul H.2.2 G.2.2 (by positivity) ((integral_nonneg fun _ ↦ (exp_pos _).le).trans H.2.2)

end Moment
end Laughlin.Swap

