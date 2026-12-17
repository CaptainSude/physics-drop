import Laughlin.InsertionFlow

/-!
# Differentiating in the position of a fixed electron

The derivative has a contribution from the original insertions and
three times the contribution from the remaining electrons.
-/
noncomputable section
open MeasureTheory Finset Real Filter
namespace Laughlin.Tracer.Plasma

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n m : ℕ}
  {d : X → X → ℝ} (G : SphereArea μ d)

include G

theorem insertion_le (z : X) (x : Fin n → X) : insertion d z x ≤ 1 :=
  prod_le_one (fun _ _ ↦ sq_nonneg _) fun _ _ ↦
    pow_le_one₀ ((G.area _).nn _) (G.unit _ _)

theorem condition_le (z : X) (A : Fin m → X) (x : Fin n → X) :
    conditioned d A z x ≤ insertion d z A ∧ conditioned d A z x ≤ insertion d z x := by
  rw [conditioned,kernel_cons G]
  have hz := insertion_nn d z x
  have hu := insertion_le G z x
  have hk := kernel_nn d A x
  constructor
  · exact mul_le_of_le_one_right (insertion_nn ..)
      (mul_le_one₀ (kernel_le G A x) (by positivity) (pow_le_one₀ hz hu))
  exact (mul_le_of_le_one_left (by positivity) (insertion_le G _ _)).trans
    ((mul_le_of_le_one_left (by positivity) (kernel_le G A x)).trans (pow_le_of_le_one hz hu
      (by decide : 3 ≠ 0)))

variable {γ : ℝ → X} {q : ℝ → X → ℝ} {D : ℝ} (H : Variation d γ q D)
include H

theorem condition_diff (A : Fin m → X) (x : Fin n → X) (t : ℝ) :
    HasDerivAt (fun u ↦ conditioned d A (γ u) x)
      (conditioned d A (γ t) x * ((∑ i, q t (A i)) + 3 * ∑ j, q t (x j))) t := by
  simp only [conditioned,kernel_cons G]
  have h := (insertion_deriv H t A).mul (((insertion_deriv H t x).pow 3).const_mul (kernel d A x))
  refine h.congr_deriv ?_
  norm_num
  ring

theorem condition_bound (A : Fin m → X) (x : Fin n → X) (t : ℝ) :
    ‖conditioned d A (γ t) x * ((∑ i, q t (A i)) + 3 * ∑ j, q t (x j))‖ ≤
      m*D + 3*(n*D) := by
  have h {k : ℕ} (b : Fin k → X) (hb : conditioned d A (γ t) x ≤ insertion d (γ t) b) :
      ‖conditioned d A (γ t) x * ∑ j, q t (b j)‖ ≤ k*D := by
    have hn : 0 ≤ conditioned d A (γ t) x := kernel_nn ..
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
    apply (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
    rw [← abs_of_nonneg (insertion_nn d (γ t) b),← abs_mul,Finset.mul_sum]
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s := univ) fun j _ ↦ cost_point H G b t j
  obtain ⟨h₁,h₂⟩ := condition_le G (γ t) A x
  rw [mul_add,mul_left_comm _ (3:ℝ)]
  refine (norm_add_le ..).trans (add_le_add (h A h₁) ?_)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact mul_le_mul_of_nonneg_left (h x h₂) (by norm_num)

end Laughlin.Tracer.Plasma
