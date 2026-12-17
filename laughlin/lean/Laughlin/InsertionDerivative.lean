import Laughlin.Entropy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating a moving insertion

Differentiate the squared half-chord, not the logarithm at a zero.
The logarithmic velocity q occurs multiplied by a vanishing square.
This gives a pointwise bound for differentiation under the integral.
-/
noncomputable section
open MeasureTheory Real Finset Filter
namespace Laughlin.Tracer.Plasma

variable {X : Type*} {N m : ℕ} {d : X → X → ℝ} {γ : ℝ → X}
  {q : ℝ → X → ℝ} {D : ℝ}

/-- q is the logarithmic derivative of the squared distance off the
diagonal. Its value on the diagonal can be taken to be zero. -/
structure Variation (d : X → X → ℝ) (γ : ℝ → X) (q : ℝ → X → ℝ) (D : ℝ) : Prop where
  diff : ∀ t y, HasDerivAt (fun u ↦ d (γ u) y ^ 2) (q t y * d (γ t) y ^ 2) t
  bounded : ∀ t y, |q t y * d (γ t) y ^ 2| ≤ D

variable (H : Variation d γ q D)
include H

theorem insertion_deriv (t : ℝ) (x : Fin N → X) :
    HasDerivAt (fun u ↦ insertion d (γ u) x)
      (insertion d (γ t) x * ∑ k, q t (x k)) t := by
  have h := HasDerivAt.fun_finset_prod (u := univ) (f := fun k u ↦ d (γ u) (x k)^2)
    (f' := fun k ↦ q t (x k)*d (γ t) (x k)^2) (fun k _ ↦ H.diff t (x k))
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro i _
  rw [insertion, ← mul_prod_erase _ _ (mem_univ i),smul_eq_mul]
  ring

theorem kernel_deriv (A : Fin m → X) (i : Fin m) (t : ℝ) (x : Fin N → X) :
    HasDerivAt (fun u ↦ kernel d (Function.update A i (γ u)) x)
      (kernel d (Function.update A i (γ t)) x * ∑ k, q t (x k)) t := by
  simp_rw [kernel_change]
  rw [mul_assoc]
  exact (insertion_deriv H t x).const_mul _

variable [MeasurableSpace X] {μ : Measure X} (geo : SphereArea μ d)
include geo

theorem cost_point (x : Fin N → X) (t : ℝ) (j : Fin N) :
    |insertion d (γ t) x * q t (x j)| ≤ D := by
  rw [insertion,← mul_prod_erase _ _ (mem_univ j),mul_comm,← mul_assoc,abs_mul]
  have he : (∏ k ∈ univ.erase j, d (γ t) (x k)^2) ≤ 1 :=
    prod_le_one (fun _ _ ↦ sq_nonneg _) fun _ _ ↦ pow_le_one₀ ((geo.area _).nn _) (geo.unit _ _)
  have hzero : (0:ℝ) ≤ ∏ k ∈ univ.erase j, d (γ t) (x k)^2 := prod_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_of_nonneg hzero]
  exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (H.bounded t _)

theorem cost_kernel (A : Fin m → X) (i : Fin m) (x : Fin N → X) (t : ℝ) :
    ‖kernel d (Function.update A i (γ t)) x * ∑ k, q t (x k)‖ ≤ N * D := by
  let c := reservoir d x * ∏ j ∈ univ.erase i, insertion d (A j) x
  have hc : 0 ≤ c :=
    mul_nonneg (reservoir_nn _ _) (prod_nonneg fun _ _ ↦ insertion_nn _ _ _)
  have hc' : c ≤ 1 := by
    refine mul_le_one₀ ?_ (prod_nonneg fun _ _ ↦ insertion_nn _ _ _) ?_
    · refine prod_le_one (fun _ _ ↦ prod_nonneg fun _ _ ↦ by split <;> positivity)
        fun j _ ↦ prod_le_one (fun _ _ ↦ by split <;> positivity) fun k _ ↦ ?_
      split
      · exact pow_le_one₀ ((geo.area _).nn _) (geo.unit _ _)
      · exact le_rfl
    · exact prod_le_one (fun _ _ ↦ insertion_nn _ _ _) fun _ _ ↦
        prod_le_one (fun _ _ ↦ sq_nonneg _) fun _ _ ↦
          pow_le_one₀ ((geo.area _).nn _) (geo.unit _ _)
  rw [Real.norm_eq_abs, kernel_change, mul_assoc, abs_mul,abs_of_nonneg hc]
  apply (mul_le_of_le_one_left (abs_nonneg _) hc').trans
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun j _ ↦ cost_point H geo x t j)

variable [IsProbabilityMeasure μ]

theorem Z_deriv (N : ℕ) (A : Fin m → X) (i : Fin m) (t : ℝ) (hm : Measurable (q t)) :
    HasDerivAt (fun u ↦ Z μ d N (Function.update A i (γ u)))
      (∫ x, kernel d (Function.update A i (γ t)) x * ∑ k, q t (x k) ∂configMeasure μ N) t := by
  let F := fun u x ↦ kernel d (Function.update A i (γ u)) (x : Fin N → X)
  let F' := fun u x ↦ F u x * ∑ k, q u (x k)
  have hi (u) : Integrable (F u) (configMeasure μ N) := kernel_int geo _ _
  have hq : Measurable (fun x : Fin N → X ↦ ∑ k, q t (x k)) :=
    Finset.measurable_sum _ fun k _ ↦ hm.comp (measurable_pi_apply k)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := t) zero_lt_one
    (Eventually.of_forall fun u ↦ (hi u).aestronglyMeasurable) (hi t)
    ((hi t).aestronglyMeasurable.mul hq.aestronglyMeasurable)
    (Eventually.of_forall fun x u _ ↦ cost_kernel H geo A i x u)
    (integrable_const (N*D)) (Eventually.of_forall fun x u _ ↦ kernel_deriv H A i u x)).2

theorem force_identity (A : Fin m → X) (i : Fin m) (t : ℝ) {ρ : X → ℝ}
    (hm : Measurable (q t)) (hi : Integrable (q t) μ)
    (hp : Marginal μ d (Function.update A i (γ t)) N ρ) :
    HasDerivAt (fun u ↦ log (Z μ d N (Function.update A i (γ u))))
      (∫ x, ρ x * q t x ∂volumeN μ N) t := by
  have h := Z_pos geo N (Function.update A i (γ t))
  refine ((Z_deriv H geo N A i t hm).log h.ne').congr_deriv ?_
  rw [hp _ hi,mul_div_cancel_left₀ _ h.ne']

end Laughlin.Tracer.Plasma

