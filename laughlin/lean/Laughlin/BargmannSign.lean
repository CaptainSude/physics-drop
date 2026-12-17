import Laughlin.PlanarProtocol
import Mathlib.LinearAlgebra.Vandermonde

/-! # The alternating character of the split Laughlin coefficients -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Occupied.Print Matrix Split Polynomial

theorem determinant (z : Config n) : polarWave 0 z = (vandermonde z).det ^ 3 := by
  rw [polar_eq,det_vandermonde]
  simp only [pow_zero,prod_const_one,mul_one,← prod_pow]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_filter]
  congr 1
  ext
  simp

theorem alternating_base : Alternating (polarWave (k := n) 0) := by
  intro z i j hij
  rw [determinant,determinant]
  change ((vandermonde z).submatrix (Equiv.swap i j) id).det ^ 3 = _
  rw [det_permute,Equiv.Perm.sign_swap hij]
  simp
  ring

theorem alternating_split (u : ℂ) : Alternating (splitWave (n := n) u) := by
  intro z i j hij
  rw [splitWave,splitWave,alternating_base z i j hij,neg_mul]
  exact congrArg (fun t ↦ -(polarWave 0 z * t)) (Equiv.prod_comp (Equiv.swap i j) (fun l ↦ z l ^ 2-u))

def expansion (z : Config n) := ∑ i ∈ range (n+1), C (part i z) * X^i

theorem expansion_eval (z : Config n) (t : ℂ) :
    (expansion z).eval t = splitWave t z := by
  rw [expansion,eval_finset_sum,split_sum]
  simp only [eval_mul,eval_C,eval_pow,eval_X,mul_comm]

theorem expansion_coeff (z : Config n) (k) : (expansion z).coeff k = part k z := by
  rw [expansion,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k ≤ n
  · simp [sum_ite_eq, Nat.lt_succ_of_le h]
  simp [sum_ite_eq,Nat.not_lt.mpr (Nat.lt_of_not_ge h),past (Nat.lt_of_not_ge h)]

theorem alternating_slot (n k) : Alternating (slot n k).eval := by
  intro z i j hij
  have he : expansion (z ∘ Equiv.swap i j) = -expansion z := by
    apply Polynomial.funext
    intro t
    rw [eval_neg,expansion_eval,expansion_eval,alternating_split t z i j hij]
  rw [Sheet.slot_eval,Sheet.slot_eval,← expansion_coeff,he,coeff_neg,expansion_coeff]

def core (n) : Core n where
  sheets := {A | Alternating A.eval}
  slots := alternating_slot n

end Laughlin.Bargmann
