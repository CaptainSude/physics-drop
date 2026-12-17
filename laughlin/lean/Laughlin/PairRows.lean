import Laughlin.AxisRows

/-!
# The alternating Clebsch–Gordan coefficient is a Wronskian

Writing the weight-b part of a wedge over ordered indices accounts
for both terms in its determinant. No factor of two is needed.
-/
noncomputable section
open Finset Real Polynomial
namespace Laughlin.Jets.Axis

variable {q k : ℕ} {S : ℝ} {P Q : ℂ[X]}

def row (q : ℕ) (x y : ℕ → ℂ) (k : ℕ) : ℂ :=
  (∑ p ∈ antidiagonal (k+1),
    ((p.2:ℂ) - p.1) * ((√(q.choose p.1 : ℝ) : ℂ) * x p.1) *
      ((√(q.choose p.2 : ℝ) : ℂ) * y p.2)) /
    (√(Z q k) : ℂ)

theorem wr_row (P Q : ℂ[X]) (k : ℕ) :
    (wr P Q).coeff k = ∑ p ∈ antidiagonal (k+1),
    ((p.2:ℂ) - p.1) * P.coeff p.1 * Q.coeff p.2 := by
  simp only [wr,coeff_sub,coeff_mul,sub_mul,sum_sub_distrib]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero,zero_mul,zero_add]
    apply sum_congr rfl
    intro p _
    rw [coeff_derivative,Nat.cast_succ]
    ring
  · rw [Finset.Nat.sum_antidiagonal_succ,← Finset.Nat.sum_antidiagonal_swap
      (f := fun p ↦ Q.coeff p.1 * (derivative P).coeff p.2)]
    simp only [Nat.cast_zero,zero_mul,zero_add,Prod.fst_swap,Prod.snd_swap]
    apply sum_congr rfl
    intro p _
    rw [coeff_derivative,Nat.cast_succ]
    ring

def scalar (q : ℕ) (S : ℝ) : ℂ := (√S : ℂ) / (√(q:ℝ) : ℂ)

theorem row_eq (hq : 1 ≤ q) (hP : P.natDegree ≤ q) (hQ : Q.natDegree ≤ q)
    (hk : k ≤ 2*q-2) (S : ℝ) :
    row q (orbital q S P) (orbital q S Q) k =
      scalar q S * orbital (2*q-2) S (wr P Q) k := by
  have h : row q (orbital q S P) (orbital q S Q) k =
      (√S : ℂ)^(k+1) * (wr P Q).coeff k / (√(Z q k) : ℂ) := by
    rw [row,wr_row,mul_sum]
    congr 1
    apply sum_congr rfl
    intro p hp
    rw [orbital_eq hP,orbital_eq hQ,← (mem_antidiagonal.mp hp),pow_add]
    ring
  rw [h,Z_eq hq hk,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul,
    scalar,orbital,Complex.ofReal_div,Complex.ofReal_pow,pow_succ]
  ring

end Laughlin.Jets.Axis
