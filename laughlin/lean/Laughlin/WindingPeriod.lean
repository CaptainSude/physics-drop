import Laughlin.ClosedBraid

/-! # The imaginary period of a nonvanishing scalar solution -/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
namespace Discriminant

theorem period {f g : ℝ → ℂ} (hg : Continuous g) (h₀ : f 0 ≠ 0) (h₁ : f 1 = f 0)
    (hf : ∀ t, HasDerivAt f (g t*f t) t) :
    ∃ k : ℤ, (∫ s in (0:ℝ)..1, (g s).im) = k*(2*π) := by
  let F := fun t ↦ ∫ s in (0:ℝ)..t, g s
  let G := fun t ↦ Complex.exp (F t)
  have hG (t : ℝ) : HasDerivAt G (G t * g t) t := by
    have hd : HasDerivAt F (g t) t := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    exact hd.cexp
  have hd (t) : HasDerivAt (f / G) 0 t :=
    ((hf t).div (hG t) (Complex.exp_ne_zero _)).congr_deriv (by ring)
  have he := is_const_of_deriv_eq_zero (f := f/G) (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) 1 0
  rw [Pi.div_apply,Pi.div_apply,h₁,show G 0 = 1 by simp [G,F],div_one,
    div_eq_iff (show G 1 ≠ 0 from Complex.exp_ne_zero _)] at he
  have hh : Complex.exp (F 1) = 1 := mul_left_cancel₀ h₀ (he.symm.trans (mul_one _).symm)
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hh
  refine ⟨k,?_⟩
  have hi : (∫ s in (0:ℝ)..1, (g s).im) = (F 1).im :=
    Complex.imCLM.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)
  rw [hi,hk]
  simp [Complex.mul_im,Complex.mul_re]

theorem derivative {ι : Type*} {f : ι → ℝ → ℂ} {g : ι → ℂ} (s : Finset ι)
    (h : ∀ i, HasDerivAt (f i) (g i * f i t) t) :
    HasDerivAt (fun u ↦ ∏ i ∈ s, f i u) ((∑ i ∈ s, g i) * ∏ i ∈ s, f i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact hasDerivAt_const _ _
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact ((h i).fun_mul ih).congr_deriv (by ring)

end Discriminant
end Laughlin.Braid
