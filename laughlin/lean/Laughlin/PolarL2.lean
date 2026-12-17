import Laughlin.PolarPowers

/-! # The orbital resolution of the identity in a fixed flux chart -/
noncomputable section
namespace Laughlin.Occupied.Polar
open MeasureTheory Real Finset Chart
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {n m q k j : ℕ} {i l : Fin (q+1)} {w : Space (q+1)}
  {μ : Measure ℂ} (M : Rim.Moments μ q) (D : Rim.Radial μ)
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem gram (w : Fin (q+1) → G) (x : ℂ) :
    (↑(‖∑ i, monomial i x • w i‖^2):ℂ) =
      ∑ i, ∑ j, (conj (monomial i x) * monomial j x) * inner ℂ (w i) (w j) := by
  have he (y : G) : inner ℂ y y = (‖y‖:ℂ)^2 := inner_self_eq_norm_sq_to_K y
  rw [Complex.ofReal_pow,← he,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [_root_.inner_sum]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_left,inner_smul_right,mul_assoc]

include M D in
theorem parseval (w : Fin (q+1) → G) :
    (∫ x, ‖∑ i, monomial i x • w i‖^2 ∂μ) =
      ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [gram]
  rw [integral_finset_sum univ (fun i _ ↦ integrable_finset_sum univ
    (fun j _ ↦ (prod_integrable M i j).mul_const (inner ℂ (w i) (w j))))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum univ (fun j _ ↦ (prod_integrable M i j).mul_const (inner ℂ (w i) (w j))),
    sum_eq_single_of_mem i (mem_univ _)]
  · have he : inner ℂ (w i) (w i) = (‖w i‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
    rw [integral_mul_const,orthogonal M D,if_pos rfl,one_mul,he,Complex.ofReal_pow]
  intro j _ h
  rw [integral_mul_const,orthogonal M D,if_neg h.symm,zero_mul]

include M in
theorem integrable_metric (v : Fin (q+1) → G) :
    Integrable (fun z ↦ ‖∑ i, monomial i z • v i‖^2) μ := by
  have h : Integrable (fun z ↦ (↑(‖∑ i, monomial i z • v i‖^2):ℂ)) μ := by
    simp_rw [gram]
    exact integrable_finset_sum univ fun i _ ↦ integrable_finset_sum univ
      fun l _ ↦ (prod_integrable M i l).mul_const _
  exact h.re

end Laughlin.Occupied.Polar
