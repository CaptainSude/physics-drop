import Laughlin.TwoBody

/-!
# Moving an arbitrary list of pins

The pins may move together and may coincide. We differentiate each
insertion as a polynomial. A bound on the derivative of the squared
distance suffices throughout.
-/
noncomputable section
open MeasureTheory Finset Real Filter
namespace Laughlin.Tracer.Plasma

variable {X : Type*} {n m : ℕ} {d : X → X → ℝ}
  {a : ℝ → Fin m → X} {q : Fin m → ℝ → X → ℝ} {D : Fin m → ℝ}

def rateAt (q : Fin m → ℝ → X → ℝ) (t : ℝ) (x : Fin n → X) :=
  ∑ i, ∑ j, q i t (x j)

variable (H : ∀ i, Variation d (fun u ↦ a u i) (q i) (D i))
include H

theorem flow_point (x : Fin n → X) (t : ℝ) :
    HasDerivAt (fun u ↦ kernel d (a u) x) (kernel d (a t) x * rateAt q t x) t := by
  have h := HasDerivAt.fun_finset_prod (u := univ)
    (f := fun i u ↦ insertion d (a u i) x)
    (f' := fun i ↦ insertion d (a t i) x * ∑ j, q i t (x j))
    (fun i _ ↦ insertion_deriv (H i) t x)
  refine (h.const_mul (reservoir d x)).congr_deriv ?_
  rw [rateAt,kernel,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase _ _ (mem_univ i),smul_eq_mul]
  ring

variable [MeasurableSpace X] {μ : Measure X} (G : SphereArea μ d)
include G

theorem flow_bound (x : Fin n → X) (t : ℝ) :
    ‖kernel d (a t) x * rateAt q t x‖ ≤ ∑ i, n * D i := by
  rw [rateAt,Finset.mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ ?_)
  simpa using cost_kernel (H i) G (a t) i x t

variable [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) (hm : ∀ i, Measurable (q i t))
include hm

theorem Z_flow :
    HasDerivAt (fun u ↦ Z μ d n (a u))
    (∫ x, kernel d (a t) x * rateAt q t x ∂configMeasure μ n) t := by
  let F := fun u x ↦ kernel d (a u) (x : Fin n → X)
  let F' := fun u x ↦ F u x * rateAt q u x
  have hi u : Integrable (F u) (configMeasure μ n) := kernel_int G _ _
  have hq : Measurable (rateAt q t (n := n)) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (hm i).comp (measurable_pi_apply j)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := t) zero_lt_one
    (Eventually.of_forall fun u ↦ (hi u).aestronglyMeasurable) (hi t)
    ((hi t).aestronglyMeasurable.mul hq.aestronglyMeasurable)
    (Eventually.of_forall fun x u _ ↦ flow_bound H G x u)
    (integrable_const (∑ i, n*D i)) (Eventually.of_forall fun x u _ ↦ flow_point H x u)).2

theorem log_derivative {ρ : X → ℝ} (hi : ∀ i, Integrable (q i t) μ)
    (hρ : Marginal μ d (a t) n ρ) :
    HasDerivAt (fun u ↦ log (Z μ d n (a u)))
      (∑ i, ∫ x, ρ x * q i t x ∂volumeN μ n) t := by
  have hp := (Z_pos G n (a t)).ne'
  refine ((Z_flow H G n t hm).log hp).congr_deriv ?_
  have hb i : Integrable (fun x ↦ kernel d (a t) x * ∑ j, q i t (x j)) (configMeasure μ n) := by
    apply Integrable.bdd_mul _ (measurable_kernel G n (a t)).aestronglyMeasurable
      ⟨1,kernel_contraction G (a t)⟩
    exact integrable_finset_sum _ fun j _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) j).integrable_comp_of_integrable (hi i)
  simp only [rateAt,Finset.mul_sum]
  simp only [Finset.mul_sum] at hb
  rw [integral_finset_sum _ (fun i _ ↦ hb i),Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp_rw [← Finset.mul_sum]
  rw [hρ _ (hi i),mul_div_cancel_left₀ _ hp]

end Laughlin.Tracer.Plasma
