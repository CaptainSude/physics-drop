import Laughlin.ChordDerivative
import Laughlin.Braid
import Laughlin.Window

/-! # The gauge potential of the moving tracers

The scalar wavefunction has the inverse phase of the electronic line
after the uniform background field is removed. This computation uses the
actual distance product defining the limiting energy space.
-/
noncomputable section
namespace Laughlin.Chart
open Complex MeasureTheory
open scoped Real
variable {m : ℕ}

def potential (z v : Config m) := ((m:ℝ)-1)/3 * area z v - winding z v/3

def logWeight (z : Config m) : ℝ :=
  -(∑ i, ∑ j, if i = j then 0 else Real.log (chord (z i) (z j))) / 6

theorem chart_weight {X : Type*} {d : X → X → ℝ} {A : Motion.Config X m}
    {z : Config m} (h : ∀ i j, i ≠ j → d (A i) (A j) ^ 2 = chord (z i) (z j)) :
    Real.log (Weighted.limit d m A) = logWeight z := by
  have ht (i j) : (if i = j then 0 else Real.log (chord (z i) (z j))) =
      2 * Real.log (Tracer.matrix d A i j) := by
    by_cases hij : i = j
    · simp [hij,Tracer.matrix]
    · rw [if_neg hij,← h _ _ hij,Real.log_pow,Tracer.matrix,if_neg hij]
      norm_num
  unfold Weighted.limit Tracer.weight logWeight
  simp_rw [Real.log_exp,ht,← Finset.mul_sum]
  ring

theorem potential_deriv {z : ℝ → Config m} {v : Config m} {t : ℝ}
    (hz : Function.Injective (z t))
    (hv : ∀ i, HasDerivAt (fun x ↦ z x i) (I*v i) t) :
    HasDerivAt (fun x ↦ logWeight (z x)) (-2 * potential (z t) v) t := by
  have h (i j) : HasDerivAt
      (fun x ↦ if i = j then 0 else Real.log (chord (z x i) (z x j)))
      (bare (z t) v i j + bare (z t) v j i) t := by
    by_cases hij : i = j
    · simpa [hij,bare] using hasDerivAt_const t (0:ℝ)
    · simpa [bare,hij,Ne.symm hij] using log_chord (hv i) (hv j) (hz.ne hij)
  refine (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ h i j).neg).div_const 6).congr_deriv ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ bare (z t) v j i),bare_sum,potential]
  ring

theorem compensated (N : ℝ) (z v : Config m) :
    modelConnection N z v + N * area z v + potential z v = 0 := by
  unfold modelConnection potential
  ring

open Braid
/-- Compare the two matched experiments to remove the smooth area term. -/
theorem tracer_exchange {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    phase (∫ t in (0:ℝ)..1, potential (exchange r t) (exchangeV r t) -
      potential (control r R t) (controlV r t)) = phase (-π/3) := by
  have h (t) : potential (exchange r t) (exchangeV r t) -
      potential (control r R t) (controlV r t) =
      (winding (control r R t) (controlV r t) - π)/3 := by
    rw [potential,potential,area_equal hr.le R,exchange_winding hr]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((control_cont hr.le hR).intervalIntegrable _ _) intervalIntegrable_const,
    control_winding hr.le hR,intervalIntegral.integral_const]
  simp

end Laughlin.Chart
