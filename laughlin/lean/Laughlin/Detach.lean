import Laughlin.TopInterpolation

/-! # Detaching a coordinate from the polar Laughlin polynomial -/
noncomputable section
namespace Laughlin.Rim
open Finset Chart

variable {n : ℕ}
def polarWave (m : ℕ) {k : ℕ} := (wave (0 : Config m) : Config k → ℂ)

theorem polar_eq (m : ℕ) {k : ℕ} (z : Config k) : polarWave m z =
    (∏ i, ∏ j, if i < j then (z j-z i)^3 else 1) * ∏ i, z i^m := by
  simp [polarWave,wave,holes]

def orientation (i : Fin (n+1)) : ℂ := ∏ j, if i < i.succAbove j then (-1:ℂ) else 1

theorem orientation_unit (i : Fin (n+1)) : ‖orientation i‖ = 1 := by
  rw [orientation,norm_prod]
  exact prod_eq_one fun j _ ↦ by split <;> simp

theorem detach (m : ℕ) (z : Config (n+1)) (i : Fin (n+1)) :
    polarWave m z = orientation i * den z i ^ 3 * z i^m * polarWave m (z ∘ i.succAbove) := by
  let f := fun j k ↦ if j < k then (z k-z j)^3 else 1
  have h : (∏ j, f i (i.succAbove j))*(∏ j, f (i.succAbove j) i) =
      orientation i * den z i ^ 3 := by
    rw [orientation,den,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with ht|ht
    · simp [f,ht,not_lt_of_ge ht.le]
    · simp [f,ht,not_lt_of_ge ht.le]; ring
  have e (j : Fin (n+1)) : (∏ k, f j k) = f j i * ∏ k, f j (i.succAbove k) :=
    Fin.prod_univ_succAbove _ _
  rw [polar_eq,polar_eq]
  change (∏ j, ∏ k, f j k) * _ = _
  rw [Fin.prod_univ_succAbove _ i,e i,show f i i = 1 by simp [f],one_mul,
    prod_congr (s₁ := univ) rfl (fun j _ ↦ e (i.succAbove j)),prod_mul_distrib,
    ← mul_assoc,h,Fin.prod_univ_succAbove (fun j ↦ z j^m) i]
  simp only [f,Fin.succAbove_lt_succAbove_iff,Function.comp_apply]
  ring

theorem cancel (m : ℕ) {z : Config (n+1)} (hz : Function.Injective z) (i : Fin (n+1)) :
    ‖(z i)^n / den z i‖^6 * ‖polarWave m z‖^2 =
    ‖z i‖^(2*(3*n+m)) * ‖polarWave m (z ∘ i.succAbove)‖^2 := by
  rw [detach m z i]
  simp only [norm_mul,norm_div,norm_pow,orientation_unit,one_mul]
  have h := norm_ne_zero_iff.mpr (den_ne hz i)
  field_simp
  ring

theorem detach_bound (m : ℕ) (z : Config (n+1)) :
    ‖polarWave m z‖^2 ≤ ((n:ℝ)+1)^5 *
      ∑ i, ‖z i‖^(2*(3*n+m)) * ‖polarWave m (z ∘ i.succAbove)‖^2 := by
  by_cases h : polarWave m z = 0
  · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
  have hz := ((wave_admissible (0 : Config m)).regular_of_ne h).1
  have he := mul_le_mul_of_nonneg_right (sixth hz) (sq_nonneg ‖polarWave m z‖)
  rw [one_mul,mul_assoc,sum_mul] at he
  simpa only [cancel m hz] using he

end Laughlin.Rim
