import Laughlin.Exterior
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Signs in the increasing occupation basis -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Occupation n)

def sgn (i : Fin n) (I : Occupation n) : ℂ := (-1:ℂ) ^ (I.filter (· < i)).card

theorem sgn_norm (i : Fin n) (I) : ‖sgn i I‖ = 1 := by simp [sgn]

theorem sgn_conj (i : Fin n) (I) : conj (sgn i I) = sgn i I := by simp [sgn]

theorem sgn_sq (i : Fin n) (I) : sgn i I * sgn i I = 1 := by
  conv_lhs => rhs; rw [← sgn_conj i I]
  rw [Complex.mul_conj,← Complex.sq_norm,sgn_norm,one_pow,Complex.ofReal_one]

theorem sgn_insert (hj : j ∉ I) (i : Fin n) :
    sgn i (insert j I) = if j < i then -sgn i I else sgn i I := by
  rw [sgn,filter_insert]
  by_cases h : j < i
  · rw [if_pos h,card_insert_of_notMem (by simp [hj]),pow_succ,if_pos h,mul_neg_one,sgn]
  rw [if_neg h,if_neg h,sgn]

theorem sgn_erase (hj : j ∈ I) (i : Fin n) :
    sgn i (I.erase j) = if j < i then -sgn i I else sgn i I := by
  have hh := sgn_insert (notMem_erase j I) i
  rw [insert_erase hj] at hh
  by_cases h : j < i
  · rw [if_pos h,hh,if_pos h,neg_neg]
  rw [if_neg h,hh,if_neg h]

theorem sgn_self (i : Fin n) (I : Occupation n) : sgn i (I.erase i) = sgn i I := by
  by_cases h : i ∈ I
  · simp [sgn_erase h]
  rw [erase_eq_of_notMem h]

end Laughlin.Occupied
