import Laughlin.TiltMoment

/-! # Polynomial control on both sides of the normalization

The smooth part and the compact logarithmic cores are allowed to be
dependent. Jensen's inequality is used with the full logarithm.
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

structure Insertion (μ : Measure Ω) (M : ℝ) where
  large : 1 ≤ M
  smooth : Ω → ℝ
  core : Ω → ℝ
  smooth_moment : Moment μ M smooth
  core_meas : Measurable core
  core_bound : ∀ x, |core x| ≤ M
  residual : Ω → ℝ
  finite : Integrable residual μ
  core_log : ∀ᵐ x ∂μ, exp (residual x) = core x
  loss : exp (-(∫ x, residual x ∂μ)) ≤ M

namespace Insertion
variable (P : Insertion μ M)

def weight (x) := P.core x * exp (P.smooth x)
def mass := ∫ x, P.weight x ∂μ
def read (f : Ω → ℝ) := (∫ x, f x * P.weight x ∂μ)/P.mass

omit [IsProbabilityMeasure μ] in
theorem finite_test (hf : Measurable f) (ha : ∀ x, |f x| ≤ a) :
    Integrable (fun x ↦ f x * P.weight x) μ := by
  apply (P.smooth_moment.2.1.const_mul (a*M)).mono'
    (hf.mul (P.core_meas.mul P.smooth_moment.1.exp)).aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),← mul_assoc]
  have he : P.smooth x ≤ 2*|P.smooth x| :=
    by linarith only [le_abs_self (P.smooth x),abs_nonneg (P.smooth x)]
  exact mul_le_mul (mul_le_mul (ha x) (P.core_bound x) (abs_nonneg _)
    ((abs_nonneg _).trans (ha x))) (exp_le_exp.mpr he) (exp_pos _).le
    (mul_nonneg ((abs_nonneg _).trans (ha x)) (zero_le_one.trans P.large))

omit [IsProbabilityMeasure μ] in
theorem integrable : Integrable P.weight μ := by
  simpa using P.finite_test (f := fun _ ↦ 1) measurable_const (a := 1) (by simp)

theorem lower : 1 ≤ M^2 * P.mass := by
  have h₀ := P.smooth_moment.lower
  have h := jensen (f := fun x ↦ P.residual x + P.smooth x)
    (P.finite.add P.smooth_moment.integrable) P.integrable
    (by filter_upwards [P.core_log] with x hx; rw [exp_add,hx,weight])
  rw [integral_add P.finite P.smooth_moment.integrable] at h
  let z := (∫ x, P.residual x ∂μ) + ∫ x, P.smooth x ∂μ
  have he : exp (-z) ≤ M^2 := by
    unfold z
    rw [neg_add,exp_add,sq]
    exact mul_le_mul P.loss h₀ (exp_pos _).le (zero_le_one.trans P.large)
  exact (show 1 = exp (-z)*exp z by rw [← exp_add,neg_add_cancel,exp_zero]).trans_le
    (mul_le_mul he h (exp_pos _).le (sq_nonneg _))

theorem positive : 0 < P.mass :=
  pos_of_mul_pos_right (zero_lt_one.trans_le P.lower) (sq_nonneg _)

end Insertion
end Laughlin.Swap

