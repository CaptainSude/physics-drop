import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.MeanInequalities
import Laughlin.Wave

/-!
# Interpolation in the last monomial

The estimate is independent of the radial measure. The power five
comes from Hölder's inequality with exponent six.
-/
noncomputable section
namespace Laughlin.Rim
open Finset Polynomial Chart

variable {n : ℕ}

def den (z : Config (n+1)) (i : Fin (n+1)) := ∏ j, (z i - z (i.succAbove j))

theorem den_eq (z : Config (n+1)) (i : Fin (n+1)) :
    den z i = ∏ j ∈ univ.erase i, (z i - z j) := by
  have hh := Fin.prod_univ_succAbove (fun j ↦ if j ≠ i then z i-z j else 1) i
  simp only [ne_eq,Fin.succAbove_ne,not_false_eq_true,↓reduceIte] at hh
  rw [← prod_filter] at hh
  simpa [den,filter_ne'] using hh.symm

theorem den_ne {z : Config (n+1)} (hz : Function.Injective z) (i : Fin (n+1)) :
    den z i ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz.ne (Fin.succAbove_ne i j).symm)

theorem top_identity {z : Config (n+1)} (hz : Function.Injective z) :
    (∑ i, (z i)^n / den z i) = 1 := by
  have hu := hz.injOn (s := (univ : Finset (Fin (n+1))))
  have hdeg : (X^n : ℂ[X]).degree < ((univ : Finset (Fin (n+1))).card : WithBot ℕ) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]; exact_mod_cast (Nat.lt_succ_self _)
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff n) (Lagrange.eq_interpolate hu hdeg)
  have hc (i : Fin (n+1)) : (Lagrange.basis univ z i).coeff n = (den z i)⁻¹ := by
    have hd : (Lagrange.basis univ z i).natDegree = n := by
      rw [Lagrange.natDegree_basis hu (mem_univ _),card_univ,Fintype.card_fin]; rfl
    apply (congrArg (Lagrange.basis univ z i).coeff hd).symm.trans
    change (Lagrange.basis univ z i).leadingCoeff = _
    rw [Lagrange.basis,leadingCoeff_prod,den_eq]
    simp [Lagrange.basisDivisor,leadingCoeff_mul]
  simpa only [Lagrange.interpolate_apply,finset_sum_coeff,coeff_C_mul,eval_pow,eval_X,hc,
    div_eq_mul_inv,coeff_X_pow,ite_true] using h.symm

theorem sixth {z : Config (n+1)} (hz : Function.Injective z) :
    1 ≤ ((n:ℝ)+1)^5 * ∑ i, ‖(z i)^n / den z i‖^6 := by
  have h := norm_sum_le (univ : Finset (Fin (n+1))) fun i ↦ (z i)^n / den z i
  rw [top_identity hz,norm_one] at h
  have ht := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f := fun i ↦ ‖(z i)^n / den z i‖) (by norm_num : (1:ℝ) ≤ 6) (fun _ _ ↦ norm_nonneg _)
  rw [show (6:ℝ)-1 = 5 by norm_num,card_univ,Fintype.card_fin,Nat.cast_succ] at ht
  norm_cast at ht
  simpa using (pow_le_pow_left₀ zero_le_one h 6).trans ht

end Laughlin.Rim
