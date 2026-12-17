import Laughlin.TiltProbes

/-!
# Centered binomial moments for the symmetric power

Index the tensor coefficients by bit strings before restricting to
the symmetric subspace. Centering the phase removes q times the mean
from the angular derivative.
-/
noncomputable section
namespace Laughlin.Spin
open Finset

abbrev Bits (q : ℕ) := Fin q → Bool
def mass (p : ℝ) {q : ℕ} (σ : Bits q) := ∏ i, if σ i then p else 1-p
def freq (p : ℝ) {q : ℕ} (σ : Bits q) := ∑ i, if σ i then 1-p else -p

def expectation (p : ℝ) (q : ℕ) (f : ℝ → ℝ) := ∑ σ : Bits q, mass p σ * f (freq p σ)

variable (p : ℝ) (q : ℕ)

theorem expectation_zero (f : ℝ → ℝ) : expectation p 0 f = f 0 := by
  simp [expectation,mass,freq]

theorem expectation_step (f : ℝ → ℝ) :
    expectation p (q+1) f =
      ∑ σ : Bits q, mass p σ * (p*f (1-p+freq p σ)+(1-p)*f (-p+freq p σ)) := by
  rw [expectation,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (q+1) ↦ Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  simp only [mass,freq,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,
    Fin.cons_succ,↓reduceIte,Bool.false_eq_true]
  ring

theorem mass_one : expectation p q (fun _ ↦ 1) = 1 := by
  induction q with
  | zero => rw [expectation_zero]
  | succ q h =>
    rw [expectation_step]
    simpa only [mul_one,add_sub_cancel] using
      (show (∑ σ : Bits q, mass p σ) = 1 by simpa [expectation] using h)

theorem mean_zero : expectation p q id = 0 := by
  induction q with
  | zero => rw [expectation_zero]; rfl
  | succ q h =>
    rw [expectation_step,← h]
    exact sum_congr rfl fun σ _ ↦ by simp only [id_eq]; ring

theorem variance : expectation p q (fun x ↦ x^2) = q*(p*(1-p)) := by
  induction q with
  | zero => rw [expectation_zero]; simp
  | succ q h =>
    rw [expectation_step]
    have hh : ((q+1:ℕ):ℝ)*(p*(1-p)) = expectation p q (fun x ↦ x^2) +
        p*(1-p)*expectation p q (fun _ ↦ 1) := by rw [h,mass_one]; push_cast; ring
    rw [hh,expectation,expectation,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun σ _ ↦ by ring

theorem fourth_step : expectation p (q+1) (fun x ↦ x^4) =
    expectation p q (fun x ↦ x^4) + 6*p*(1-p)*expectation p q (fun x ↦ x^2) +
      (p*(1-p)^4+(1-p)*p^4) := by
  generalize ht : p*(1-p)^4+(1-p)*p^4 = c
  have he : c = c * expectation p q (fun _ ↦ 1) +
      4*(p*(1-p)^3-(1-p)*p^3)*expectation p q id := by rw [mass_one,mean_zero]; ring
  rw [expectation_step,he]
  simp only [expectation,mul_sum,← sum_add_distrib,id_eq]
  exact sum_congr rfl fun σ _ ↦ by rw [← ht]; ring

end Laughlin.Spin
