import Laughlin.TiltDensity

/-! # One identity for changing the sample and estimating a covariance -/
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

def difference (f g : Ω → ℝ) (z : Ω × Ω) :=
  (f z.1 - f z.2)*g z.1*(P.core z.1*Q.core z.2)

def logs (z : Ω × Ω) := P.smooth z.1 + Q.smooth z.2

theorem read_unit : P.read (fun _ ↦ 1) = 1 := by
  simp only [read,one_mul]
  exact div_self P.positive.ne'

theorem identity (hf : Test L a f) (hg : Test R b g) :
    let H z := P.difference Q f g z * exp (P.logs Q z)
    Integrable H (μ.prod ν) ∧
    (∫ z, H z ∂μ.prod ν) =
      (P.read (fun x ↦ f x * g x)-P.read g * Q.read f) * (P.mass*Q.mass) := by
  let h₁ x := f x*g x*P.weight x
  let h₂ x := g x*P.weight x
  let h₃ x := f x*Q.weight x
  have hh : Integrable h₁ μ := P.finite_test (hf.meas.mul hg.meas) (a := a*b)
    (fun x ↦ by rw [abs_mul]; exact mul_le_mul (hf.bound x) (hg.bound x) (abs_nonneg _) hf.nn)
  have hi : Integrable h₂ μ := P.finite_test hg.meas hg.bound
  have hj : Integrable h₃ ν := Q.finite_test hf.meas hf.bound
  have he : (fun z ↦ P.difference Q f g z * exp (P.logs Q z)) =
      (fun z : Ω × Ω ↦ h₁ z.1 * Q.weight z.2 - h₂ z.1*h₃ z.2) := by
    funext z
    simp only [difference,logs,h₁,h₂,h₃,weight,exp_add]
    ring
  dsimp only
  rw [he]
  refine ⟨(hh.mul_prod Q.integrable).sub (hi.mul_prod hj),?_⟩
  rw [integral_sub (hh.mul_prod Q.integrable) (hi.mul_prod hj),integral_prod_mul h₁ Q.weight,
    integral_prod_mul h₂ h₃]
  change _ - _ = ((∫ x, h₁ x ∂μ)/P.mass -
    (∫ x, h₂ x ∂μ)/P.mass * ((∫ x, h₃ x ∂ν)/Q.mass)) * (P.mass*Q.mass)
  rw [show (∫ x, Q.weight x ∂ν) = Q.mass from rfl]
  have hp := P.positive
  have hq := Q.positive
  field_simp

theorem transfer {p q : Fin k → Ω → Ω → Prop}
    (T : Partition p q (P.difference Q f g) (P.logs Q) c)
    (W : ∀ i, Window μ ν (p i) (q i) ε)
    (hk : 1 ≤ k) (he : 0 ≤ ε) (hf : Test L a f) (hg : Test R b g) :
    |P.read (fun x ↦ f x*g x) - P.read g * Q.read f| ≤
      M^4 * price k c ε (M^2) := by
  obtain ⟨hi,hv⟩ := P.identity Q hf hg
  have hh := P.smooth_moment.copies Q.smooth_moment
  have hu := T.compare W hk he hi hh.2.1 hh.2.2
  rw [hv,abs_mul,abs_of_pos (mul_pos P.positive Q.positive)] at hu
  have h₁ : 1 ≤ M^4 * (P.mass * Q.mass) := by
    apply (one_le_mul_of_one_le_of_one_le P.lower Q.lower).trans_eq
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ M^4))
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (abs_nonneg _) h₁

end Insertion
end Laughlin.Swap

