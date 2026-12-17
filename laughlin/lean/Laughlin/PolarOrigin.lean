import Laughlin.PolarSubspaces
import Laughlin.PolarSpectrum

/-! # A multiple point at the origin deletes exactly the lowest angular modes -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Cut
variable {u v : Fin (q+1) → ℂ} {s t : Fin (q+1)}

def origin (m : ℕ) := sites (0 : Config m)

def unit (i : Fin n) (j : Fin n) : ℂ := if i = j then 1 else 0

theorem unit_lower (i : Fin n) : lower (unit i) = erase i := by
  rw [lower,sum_eq_single_of_mem i (mem_univ _)]
  · simp [unit]
  intro j _ h
  simp [unit,h.symm]
  apply ContinuousLinearMap.ext; intro x; rw [ContinuousLinearMap.smul_apply,zero_smul]; rfl

theorem unit_raise (i : Fin n) : raise (unit i) = put i := by
  rw [raise,sum_eq_single_of_mem i (mem_univ _)]
  · simp [unit]
  intro j _ h
  simp [unit,h.symm]
  apply ContinuousLinearMap.ext; intro x; rw [ContinuousLinearMap.smul_apply,zero_smul]; rfl

theorem axis_left (i : Fin (q+1)) (v : Fin (q+1) → ℂ) : dot (unit i) v = v i := by
  rw [dot,sum_eq_single_of_mem i (mem_univ _)]
  · simp [unit]
  intro j _ h
  rw [unit,if_neg h.symm,map_zero,zero_mul]

theorem axis_right (i : Fin (q+1)) (v : Fin (q+1) → ℂ) : dot v (unit i) = conj (v i) := by
  rw [dot,sum_eq_single_of_mem i (mem_univ _)]
  · simp [unit]
  intro j _ h
  rw [unit,if_neg h.symm,mul_zero]

open Polynomial
theorem axis_coeff (v : Fin (q+1) → ℂ) (i : Fin (q+1)) :
    (poly v).coeff i.val = conj (v i) * (scale i:ℂ) := by
  rw [poly,finset_sum_coeff,sum_eq_single_of_mem i (mem_univ _)]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  intro j _ h
  rw [coeff_C_mul_X_pow,if_neg (fun e ↦ h (Fin.ext e.symm))]

theorem excluded_low (h : s.val < m) : Excluded (origin m) (unit s) := by
  intro u hu
  have he := divisible hu (poly_eval u)
  have hh : X^m ∣ poly u := by simpa [holes] using he
  have hz := X_pow_dvd_iff.mp hh s.val h
  rw [axis_coeff] at hz
  rw [axis_right]
  exact (mul_eq_zero.mp hz).resolve_right (Complex.ofReal_ne_zero.mpr (scale_pos s).ne')

theorem high_allowed (hm : m ≤ s.val) : Allowed (origin m) (unit s) := by
  let P := C (scale s:ℂ)*X^s.val
  refine product_allowed (hm.trans (Nat.le_of_lt_succ s.isLt)) (P := P) ?_ ?_ ?_
  · exact natDegree_mul_le.trans (by simp; omega)
  · rw [show holes (0 : Config m) = X^m by simp [holes]]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _
  intro z
  rw [form,axis_left,curve_value]
  simp [P,mono,site,Turn.pair]

end Laughlin.Occupied.Polar
