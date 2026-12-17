import Laughlin.WardStation
import Mathlib.Analysis.Complex.Liouville

/-! # Removing the sources near the moving pole -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

namespace Field

theorem bound (hf : Integrable f μ) (h : ∀ᵐ y ∂μ, 1 ≤ dist z y) :
    ‖field μ z f‖ ≤ ∫ y, |f y| ∂μ := by
  apply norm_integral_le_of_norm_le hf.abs
  filter_upwards [h] with y hy
  rw [norm_mul,kernel,norm_inv,Complex.norm_real,Real.norm_eq_abs,← dist_eq_norm]
  exact mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hy)

theorem regular (hf : Integrable f μ) (he : ∀ z, FiniteAt μ z f)
    (h : ∀ᵐ y ∂μ, 2 ≤ dist z y) :
    DifferentiableAt ℂ (fun w ↦ field μ w f) z := by
  let F (x y : ℂ) := (f y:ℂ) * kernel x y
  let G (x y : ℂ) := F x y * -kernel x y
  have hm : AEStronglyMeasurable (G z) μ :=
    (he z).aestronglyMeasurable.mul (show Measurable (fun y ↦ -kernel z y) from
      (measurable_const.sub measurable_id).inv.neg).aestronglyMeasurable
  have hi (y) (hy : 2 ≤ dist z y) (x) (hx : x ∈ Metric.ball z 1) : 1 ≤ ‖x-y‖ := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle z x y,dist_comm z x,hy,Metric.mem_ball.mp hx]
  have hb : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball z 1, ‖G x y‖ ≤ |f y| := by
    filter_upwards [h] with y hy x hx
    have hu := inv_le_one_of_one_le₀ (hi y hy x hx)
    simp only [G,F,norm_mul,norm_neg,kernel,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) hu).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu)
  have hd : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball z 1,
      HasDerivAt (fun s ↦ F s y) (G x y) x := by
    filter_upwards [h] with y hy x hx
    have hp : x-y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hi y hy x hx))
    refine ((((hasDerivAt_id' x).sub_const y).fun_inv hp).const_mul (f y:ℂ)).congr_deriv ?_
    unfold G F kernel; simp only [div_eq_mul_inv,← inv_pow]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) (x₀ := z)
    zero_lt_one (Eventually.of_forall fun x ↦ (he x).aestronglyMeasurable) (he z) hm
    hb hf.abs hd).2.differentiableAt

end Field
end Laughlin.Plane

