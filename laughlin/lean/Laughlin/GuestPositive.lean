import Laughlin.GuestLatitudes

/-! # Positivity of the density off the source -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}
variable [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure ν] in
theorem density_pos (G : SphereArea μ d) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (ha : 0 < d a x) (n : ℕ) : 0 < density μ d k q a n x := by
  refine div_pos ?_ (positive G hk hq a (n+1))
  let f := fun y : Fin n → X ↦ W d k q a (Fin.cons x y)
  have hf : Measurable f := (measurable_W G k q a _).comp (meas_cons_fixed _)
  have hi : Integrable f (configMeasure μ n) := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ contraction G hk hq a _)
  have hp : ∀ᵐ y ∂configMeasure μ n, 0 < f y := by
    filter_upwards [kernel_ae G n (fun _ : Fin 0 ↦ a),
      G.toGeometry.ae_anchor a n,G.toGeometry.ae_anchor x n] with y hy h₁ h₂
    simp [Plasma.kernel] at hy
    have h₃ : 0 < insertion d a y := Finset.prod_pos fun i _ ↦ pow_pos (h₁ i) _
    have h₄ : 0 < insertion d x y := Finset.prod_pos fun i _ ↦ pow_pos (h₂ i) _
    unfold f
    rw [cons_W]
    positivity
  apply (integral_pos_iff_support_of_nonneg (f := f) (fun _ ↦ W_nn ..) hi).mpr
  have he : Function.support f =ᵐ[configMeasure μ n] univ := by
    filter_upwards [hp] with y hy
    exact propext (iff_of_true hy.ne' (mem_univ y))
  rw [measure_congr he,measure_univ]
  exact one_pos

theorem pos_profile (B : Axes μ d R) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (a : X) (n : ℕ) (hu : u ∈ Ioc (0:ℝ) ↑(n+1:ℕ)) :
    0 < profile B k q a n u := by
  apply density_pos B.area hk hq
  rw [level B a,clip_eq (normalized n ⟨hu.1.le,hu.2⟩)]
  exact sqrt_pos.mpr (div_pos hu.1 (by positivity))

theorem nn_profile (B : Axes μ d R) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) (u : ℝ) :
    0 ≤ profile B k q a n u :=
  div_nonneg (integral_nonneg (fun _ ↦ W_nn ..)) (positive B.area hk hq a _).le

omit [IsProbabilityMeasure μ] in
theorem zero_profile (B : Axes μ d R) (k : ℝ) (hq : 0 < q) (a : X) (n : ℕ) :
    profile B k q a n 0 = 0 := by
  simp only [profile,radial,density,marginalize,cons_W,level B a,zero_div,clip,
    max_self,min_eq_right zero_le_one,sqrt_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,
    zero_rpow hq.ne',mul_zero,integral_zero]

end Laughlin.Guest
