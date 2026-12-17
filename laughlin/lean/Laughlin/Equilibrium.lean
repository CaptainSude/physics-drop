import Laughlin.ConditionalFlow

/-!
# The first Yvon–Born–Green equation

This is an identity of derivatives of the explicitly normalized one-body
density. The field on the right is integrated against the factorial
two-body density. No asymptotic input or assumption of screening is used.
-/
noncomputable section
open MeasureTheory Finset Real Filter
namespace Laughlin.Tracer.Plasma
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {m : ℕ} {d : X → X → ℝ} (G : SphereArea μ d)
  {γ : ℝ → X} {q : ℝ → X → ℝ} {D : ℝ} (H : Variation d γ q D)
  (A : Fin m → X) (n : ℕ) (t : ℝ) (hm : Measurable (q t))

include G H hm

theorem condition_flow :
    HasDerivAt (fun u ↦ marginalize μ (kernel d A (N := n+1)) (γ u))
      (∫ x, conditioned d A (γ t) x * ((∑ i, q t (A i)) +
        3 * ∑ j, q t (x j)) ∂configMeasure μ n) t := by
  let F := fun u x ↦ conditioned d A (γ u) (x : Fin n → X)
  let F' := fun u x ↦ F u x * ((∑ i, q u (A i)) + 3 * ∑ j, q u (x j))
  have hi u : Integrable (F u) (configMeasure μ n) := conditional_int G _ _ _
  have hq : Measurable (fun x : Fin n → X ↦ ∑ j, q t (x j)) :=
    Finset.measurable_sum _ fun j _ ↦ hm.comp (measurable_pi_apply j)
  have hd : Measurable (F' t) :=
    (conditioned_meas G _ A _).mul (measurable_const.add (measurable_const.mul hq))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := t) zero_lt_one
    (Eventually.of_forall fun u ↦ (hi u).aestronglyMeasurable) (hi t) hd.aestronglyMeasurable
    (Eventually.of_forall fun x u _ ↦ condition_bound G H A x u)
    (integrable_const ((m:ℝ)*D + 3*(n*D)))
    (Eventually.of_forall fun x u _ ↦ condition_diff G H A x u)).2

theorem ybg (hi : Integrable (q t) μ) :
    HasDerivAt (fun u ↦ rho μ d A (n+1) (γ u))
      (rho μ d A (n+1) (γ t) * (∑ i, q t (A i)) +
        3 * (∫ y, second μ d A n (γ t) y * q t y ∂volumeN μ (n+2))) t := by
  have he := condition_flow G H A (n+1) t hm
  have h₁ := (conditional_int G (n+1) A (γ t)).mul_const (∑ i, q t (A i))
  have h₂ := (conditional_sum G (n+1) A (γ t) hi).const_mul 3
  refine (he.div_const (Z μ d (n+2) A)).congr_deriv ?_
  simp only [mul_add,mul_left_comm (conditioned d A (γ t) _) 3]
  rw [integral_add h₁ h₂,integral_mul_const,integral_const_mul,
    conditional_marginal G A n _ hi]
  have hp := (Z_pos G (n+2) A).ne'
  change (_ * _ + 3 * (Z μ d (n+2) A * _)) / Z μ d (n+2) A =
    ((∫ x, conditioned d A (γ t) x ∂configMeasure μ (n+1)) / Z μ d (n+2) A) * _ + _
  field_simp

end Laughlin.Tracer.Plasma
