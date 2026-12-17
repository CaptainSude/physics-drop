import Laughlin.ColumnSelection

/-!
# The two parity constraints at a split zero

Telescoping gives the full equations including s = 0. In particular,
there is no division by a distance between the two points.
-/
noncomputable section
namespace Laughlin.Split
open Finset Real Chart
variable {n k i j q N : ℕ} {s t R u : ℝ}
open Rim
open Polynomial

def quad (u : ℂ) : ℂ[X] := X^2-C u

theorem parity_sum (hi : i ≤ 1) (u : ℂ) (Q : ℂ[X]) (k : ℕ) :
    ∑ j ∈ range (k+1), u^j * (quad u * Q).coeff (i+2*j) =
      -(u^(k+1) * Q.coeff (i+2*k)) := by
  induction k with
  | zero =>
    simp [quad,sub_mul,coeff_sub,coeff_X_pow_mul',show ¬ 2 ≤ i by omega]
  | succ k ih =>
    rw [sum_range_succ,ih,quad,sub_mul,coeff_sub,coeff_X_pow_mul',
      if_pos (by omega),show i+2*(k+1)-2 = i+2*k by omega,coeff_C_mul,pow_succ u (k+1)]
    ring

theorem root_sum (hi : i ≤ 1) (hq : 1 ≤ q) (u : ℂ) (Q : ℂ[X]) (h : Q.natDegree ≤ q) :
    ∑ j ∈ range (q+1), u^j * (quad u * Q).coeff (i+2*j) = 0 := by
  rw [parity_sum hi,coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i+2*q)]
  ring

def quotient (u : ℂ) (z : Config n) : ℂ[X] :=
  firstSlice 0 z * C (∏ i, (z i^2-u))

theorem slice (u t : ℂ) (z : Config n) :
    splitWave u (Fin.cons t z) = (quad u * quotient u z).eval t := by
  rw [splitWave,firstSlice_eval,Fin.prod_univ_succ]
  simp [quotient,quad,eval_prod]; ring

theorem quotient_degree (u : ℂ) (z : Config n) : (quotient u z).natDegree ≤ 3*n := by
  have he : (∏ i, (X-C (z i))^3).natDegree = 3*n := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).pow _)]
    simp [natDegree_pow,mul_comm]
  unfold quotient firstSlice
  simp only [pow_zero,mul_one]
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  exact natDegree_mul_le.trans (by rw [he,natDegree_C,add_zero])

theorem slice_degree (u : ℂ) (z : Config n) :
    (quad u * quotient u z).natDegree ≤ flux (n+1) 2 := by
  have h : (quad u).natDegree ≤ 2 := natDegree_sub_le .. |>.trans (by simp)
  apply natDegree_mul_le.trans
  exact (add_le_add h (quotient_degree ..)).trans (by unfold flux; omega)

end Laughlin.Split
