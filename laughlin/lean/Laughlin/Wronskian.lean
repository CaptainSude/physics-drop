import Laughlin.Balanced
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The coherent pair column

The coordinates of a pair annihilation column are linear combinations of
Wronskians. The scalar normalization of the coherent resolution is absorbed
into the coefficient array. We verify both cancellations, at the top
degree and in the derivative of the common divisor.
-/
noncomputable section
open Polynomial Finset
namespace Laughlin.Jets

def wr (P Q : ℂ[X]) := P * derivative Q - Q * derivative P

theorem wr_mul (L P Q) : wr (L*P) (L*Q) = L^2 * wr P Q := by
  simp only [wr,derivative_mul]
  ring

theorem wr_degree {P Q : ℂ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (wr P Q).natDegree ≤ 2*d-2 := by
  have hP' := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
  have hQ' := (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hQ 1)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [wr,coeff_sub]
  by_cases he : j = d + (d-1)
  · rw [he,coeff_mul_add_eq_of_natDegree_le hP hQ',coeff_mul_add_eq_of_natDegree_le hQ hP',
      coeff_derivative,coeff_derivative,Nat.sub_add_cancel hd]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (show P.natDegree + (derivative Q).natDegree < j by omega)),
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (show Q.natDegree + (derivative P).natDegree < j by omega)),sub_zero]

variable {n r q : ℕ} {S U : ℝ} {a b : ℂ}

def component (p : Fin n → ℂ[X]) (c : Fin n → Fin n → ℂ) :=
  ∑ i, ∑ j, C (c i j) * wr (p i) (p j)

def column (q : ℕ) (S : ℝ) (p : Fin n → ℂ[X]) (c : Fin r → Fin n → Fin n → ℂ) :=
  ∑ l, sq (2*q-2) S (component p (c l))

theorem component_mul (p : Fin n → ℂ[X]) (c) (L : ℂ[X]) :
    component (fun i ↦ L * p i) c = L^2 * component p c := by
  simp only [component,wr_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem component_degree {p : Fin n → ℂ[X]} (hq : 3 ≤ q)
    (hp : ∀ i, (p i).natDegree + 2 ≤ q) (c) :
    (component p c).natDegree + 4 ≤ 2*q-2 := by
  have hd (i) : (p i).natDegree ≤ q-2 := by have := hp i; omega
  have he : (component p c).natDegree ≤ 2*(q-2)-2 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (wr_degree (by omega) (hd i) (hd j))
  omega

theorem compare_double {P : ℂ[X]} (hS : (q:ℝ) ≤ S) (hP : P.natDegree + 4 ≤ q)
    (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) :
    sq q S (quad a ^ 2 * P) ≤ (stretch U ^ 2)^2 * sq q S (quad b ^ 2 * P) := by
  have hp (z : ℂ) : (quad z * P).natDegree + 2 ≤ q := by
    have h := natDegree_mul_le (p := quad z) (q := P)
    rw [quad_degree] at h
    omega
  have h := compare hS (hp a) ha hb
  rw [mul_left_comm (quad b)] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (compare hS (hp b) ha hb) (stretch_pos U).le)
  rw [← mul_assoc,← pow_two,← mul_assoc,← pow_two,← mul_assoc,← pow_two] at hh
  have hh' := pow_le_pow_left₀ (size_nn ..) hh 2
  rw [mul_pow,size_sq hS,size_sq hS] at hh'
  exact hh'

theorem compare_column {p : Fin n → ℂ[X]} (hq : 3 ≤ q) (hS : ((2*q-2:ℕ):ℝ) ≤ S)
    (hp : ∀ i, (p i).natDegree + 2 ≤ q) (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U)
    (c : Fin r → Fin n → Fin n → ℂ) :
    column q S (fun i ↦ quad a * p i) c ≤
      (stretch U ^ 2)^2 * column q S (fun i ↦ quad b * p i) c := by
  unfold column
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [component_mul,component_mul]
  exact compare_double hS (component_degree hq hp (c l)) ha hb

end Laughlin.Jets

