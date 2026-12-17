import Laughlin.SwapMonomial

/-! # Counting ordered products and summing the Taylor polynomial -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

variable {Z : Fin (k+1) → Ω × Ω → ℝ} {V : Ω × Ω → ℝ}
  {p : Fin k → Ω → Ω → Prop} {q : Fin k → Ω → Ω → Prop}

namespace Strips
variable (P : Strips p q F Z a b) (W : ∀ i, Window μ ν (p i) (q i) ε)
include P W

theorem power (hj : j < k) :
    Integrable (fun x ↦ F x * (∑ i, Z i x)^j) (μ.prod ν) ∧
    |∫ x, F x * (∑ i, Z i x)^j ∂μ.prod ν| ≤ 3*ε*a^2*((k+1:ℕ)*b)^j := by
  have he (x) : F x * (∑ i, Z i x)^j =
      ∑ w : Fin j → Fin (k+1), monoTerm F Z w x := by
    have hh := Fintype.prod_sum (κ := fun _ : Fin j ↦ Fin (k+1)) (fun _ z ↦ Z z x)
    rw [prod_const,card_univ,Fintype.card_fin] at hh
    rw [hh,mul_sum]; rfl
  have ht (w : Fin j → Fin (k+1)) (_ : w ∈ univ) := (P.monomial W hj w).1
  simp_rw [he]
  refine ⟨integrable_finset_sum _ ht,?_⟩
  rw [integral_finset_sum _ ht]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _ ↦ (P.monomial W hj i).2)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,mul_pow]; ring

def approx (k : ℕ) (x : ℝ) := ∑ j ∈ range k, x^j / (j.factorial:ℝ)
def sumCost (k : ℕ) (a b ε : ℝ) := k * (3*ε*a^2*((k+1:ℕ)*b)^k)

theorem polynomial (he : 0 ≤ ε) :
    Integrable (fun x ↦ F x * approx k (∑ i, Z i x)) (μ.prod ν) ∧
    |∫ x, F x * approx k (∑ i, Z i x) ∂μ.prod ν| ≤ sumCost k a b ε := by
  have ht (j) (hj : j ∈ range k) :=
    (P.power W (mem_range.mp hj)).1.div_const (j.factorial:ℝ)
  simp only [approx,mul_sum,← mul_div_assoc]
  refine ⟨integrable_finset_sum _ ht,?_⟩
  rw [integral_finset_sum _ ht]
  apply (abs_sum_le_sum_abs ..).trans
  have hb : 1 ≤ (k+1:ℕ)*b := one_le_mul_of_one_le_of_one_le (by simp) P.size
  apply le_trans _ (le_of_eq (show (∑ _ ∈ range k, 3*ε*a^2*((k+1:ℕ)*b)^k)
    = sumCost k a b ε by rw [sum_const,card_range,nsmul_eq_mul,sumCost]))
  apply sum_le_sum
  intro j hj
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
  rw [integral_div,abs_div,abs_of_nonneg (zero_le_one.trans hf)]
  apply (div_le_self (abs_nonneg _) hf).trans
  apply (P.power W (mem_range.mp hj)).2.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (mem_range.mp hj).le) (by positivity)

end Strips
end Laughlin.Swap

