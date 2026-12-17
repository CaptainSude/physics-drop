import Laughlin.OuterMass

/-!
# Interpolation at the origin

Cubic repulsion transfers the lowest mode of the removed electron to
three extra zeros in the remaining wavefunction.
-/
noncomputable section
namespace Laughlin.Rim
open Finset Polynomial Chart

variable {n : ℕ}

def rest (z : Config (n+1)) (i : Fin (n+1)) := ∏ j, -z (i.succAbove j)

theorem rest_eq (z : Config (n+1)) (i : Fin (n+1)) :
    rest z i = ∏ j ∈ univ.erase i, -z j := by
  have hh := Fin.prod_univ_succAbove (fun j ↦ if j ≠ i then -z j else 1) i
  simp only [ne_eq,Fin.succAbove_ne,not_false_eq_true,↓reduceIte] at hh
  rw [← prod_filter] at hh
  simpa [rest,filter_ne'] using hh.symm

theorem bottom_identity {z : Config (n+1)} (hz : Function.Injective z) :
    (∑ i, rest z i / den z i) = 1 := by
  have hh := congrArg (eval 0) (Lagrange.sum_basis hz.injOn
    (univ_nonempty : (univ : Finset (Fin (n+1))).Nonempty))
  rw [eval_finset_sum,eval_one] at hh
  refine (sum_congr rfl fun i _ ↦ ?_).trans hh
  rw [rest_eq,den_eq,Lagrange.basis,eval_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro j _
  simp [Lagrange.basisDivisor,div_eq_inv_mul]

theorem sixth_bottom {z : Config (n+1)} (hz : Function.Injective z) :
    1 ≤ ((n:ℝ)+1)^5 * ∑ i, ‖rest z i / den z i‖^6 := by
  have h := norm_sum_le (univ : Finset (Fin (n+1))) fun i ↦ rest z i / den z i
  rw [bottom_identity hz,norm_one] at h
  have ht := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f := fun i ↦ ‖rest z i / den z i‖) (by norm_num : (1:ℝ) ≤ 6) (fun _ _ ↦ norm_nonneg _)
  rw [show (6:ℝ)-1 = 5 by norm_num,card_univ,Fintype.card_fin,Nat.cast_succ] at ht
  norm_cast at ht
  simpa using (pow_le_pow_left₀ zero_le_one h 6).trans ht

theorem raise_wave (m : ℕ) (z : Config n) :
    polarWave (m+3) z = polarWave m z * (∏ i, z i)^3 := by
  simp only [polar_eq,pow_add,prod_mul_distrib,prod_pow,mul_assoc]

theorem cancel_bottom (m : ℕ) {z : Config (n+1)} (hz : Function.Injective z)
    (i : Fin (n+1)) :
    ‖rest z i / den z i‖^6 * ‖polarWave m z‖^2 =
    ‖z i‖^(2*m) * ‖polarWave (m+3) (z ∘ i.succAbove)‖^2 := by
  rw [detach m z i,raise_wave]
  simp only [norm_mul,norm_div,norm_pow,orientation_unit,one_mul,rest,norm_prod,norm_neg,
    Function.comp_apply]
  have h := norm_ne_zero_iff.mpr (den_ne hz i)
  field_simp
  ring

theorem bottom_bound (m : ℕ) (z : Config (n+1)) :
    ‖polarWave m z‖^2 ≤ ((n:ℝ)+1)^5 *
      ∑ i, ‖z i‖^(2*m) * ‖polarWave (m+3) (z ∘ i.succAbove)‖^2 := by
  by_cases h : polarWave m z = 0
  · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
  have hz := ((wave_admissible (0 : Config m)).regular_of_ne h).1
  have he := mul_le_mul_of_nonneg_right (sixth_bottom hz) (sq_nonneg ‖polarWave m z‖)
  rw [one_mul,mul_assoc,sum_mul] at he
  simpa only [cancel_bottom m hz] using he

end Laughlin.Rim
