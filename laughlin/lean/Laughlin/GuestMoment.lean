import Laughlin.GuestTangent

/-!
# Exact first radial moment of the one-point density

Area is N times probability measure. Radial distance here is the
*unscaled* squared half chord, in the unit interval.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
variable [IsProbabilityMeasure μ]

def first (μ : Measure X) (d : X → X → ℝ) (k q : ℝ) (a : X) (n : ℕ) :=
  ∫ x, density μ d k q a n x * square d a x ∂volumeN μ (n+1)

theorem int_square (G : SphereArea μ d) (a : X) : Integrable (square d a) μ := by
  have hm : Measurable (square d a) := (G.area a).meas.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [square,norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ ((G.area _).nn _) (G.unit _ _)

theorem sum_int (G : SphereArea μ d) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (N : ℕ) :
    Integrable (fun x ↦ W d k q a x * radialSum d a x) (configMeasure μ N) := by
  apply Integrable.bdd_mul _ (measurable_W G k q a N).aestronglyMeasurable
    ⟨1,contraction G hk hq a⟩
  exact integrable_finset_sum _ fun i _ ↦
    (measurePreserving_eval (fun _ : Fin N ↦ μ) i).integrable_comp_of_integrable (int_square G a)

theorem marginal (G : SphereArea μ d) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ)
    {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, W d k q a x * (∑ i, f (x i)) ∂configMeasure μ (n+1)) =
    mass μ d k q a (n+1) * ∫ x, density μ d k q a n x * f x ∂volumeN μ (n+1) := by
  rw [integrate_sum (sym G k q a _) (measurable_W G _ _ _ _) (contraction G hk hq a) hf]
  simp only [density,div_mul_eq_mul_div,integral_div,mul_div_cancel₀ _
    (positive G hk hq a _).ne']

theorem count (G : SphereArea μ d) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) :
    (∫ x, density μ d k q a n x ∂volumeN μ (n+1)) = ↑(n+1:ℕ) := by
  have he := marginal G hk hq a n (f := fun _ ↦ 1) (integrable_const _)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    integral_mul_const] at he
  exact mul_left_cancel₀ (positive G hk hq a (n+1)).ne' he.symm

variable [IsProbabilityMeasure ν]

theorem variational (D : Regular B) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) (l : ℝ) :
    (degree k q (n+1)*l+1)-(exp l-1)*(power k q (n+1)*first μ d k q a n) ≤ 1 := by
  have hp := positive B.area hk hq a (n+1)
  have hi := (integrable_W B.area hk hq a (n+1)).const_mul (degree k q (n+1)*l+1)
  have hj := (sum_int B.area hk hq a (n+1)).const_mul ((exp l-1)*power k q (n+1))
  have he := upper_integral (hi.sub' hj) (tangent B a hk hq l) (fun x ↦
    mul_nonneg (exp_pos _).le (W_nn ..))
  rw [← invariant D a hk hq (n+1) l, ENNReal.ofReal_le_ofReal_iff hp.le,integral_sub hi hj,
    integral_const_mul,integral_const_mul] at he
  simp only [radialSum] at he
  rw [marginal B.area hk hq a n (int_square B.area a)] at he
  apply le_of_mul_le_mul_left _ hp
  unfold first
  unfold mass at *
  linarith only [he]

theorem moment (D : Regular B) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) :
    first μ d k q a n = degree k q (n+1) / power k q (n+1) := by
  rw [eq_div_iff (power_pos hk hq n).ne',mul_comm]
  exact (tangent_scalar (variational D hk hq a n)).symm

end Laughlin.Guest
