import Laughlin.Paths
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A shell estimate for approximately invariant densities

We need only the circular mean of the *bare* Green kernel. All statements
about its integral against a nonconstant particle density are proved below,
including the contribution at the center and the covariance cancellation.
-/

noncomputable section
open MeasureTheory Set Function
namespace Laughlin

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {U : Set X}

/-- Rotations preserving the area of a cap. -/
structure Orbit (μ : Measure X) (U : Set X) (Θ : Type*) [MeasurableSpace Θ] where
  rot : Θ → X ≃ᵐ X
  meas : Measurable (fun p : Θ × X ↦ rot p.1 p.2)
  inv : ∀ t, MeasurePreserving (rot t) (μ.restrict U) (μ.restrict U)
  cap : MeasurableSet U

/-- Useful elementary boundedness lemma for the singular Green field. -/
theorem weighted_integrable {k f : X → ℝ} (hk : Integrable k μ)
    (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    Integrable (fun x ↦ f x * k x) μ :=
  hk.bdd_mul hf.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using hb)

namespace Orbit
variable (R : Orbit μ U Θ) {k f : X → ℝ} {s : Scale} {i : ℕ}

/-- For a fixed rotation, replacing the rotated density by the original
one costs its oscillation times the local L¹ norm of the kernel. -/
theorem turn (t : Θ) (hk : IntegrableOn k U μ) (mass : (∫ x in U, |k x| ∂μ) ≤ s.B)
    (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (osc : ∀ x ∈ U, s.Err i (f x - f (R.rot t x))) :
    s.Err (i+1) ((∫ x in U, f x * k x ∂μ) - ∫ x in U, f x * k (R.rot t x) ∂μ) := by
  have ho := R.inv t
  have hkt : Integrable (fun x ↦ k (R.rot t x)) (μ.restrict U) :=
    (ho.integrable_comp_emb (g := k) (R.rot t).measurableEmbedding).mpr hk
  have hfkt : Integrable (fun x ↦ f (R.rot t x) * k (R.rot t x)) (μ.restrict U) :=
    (ho.integrable_comp_emb (g := fun x ↦ f x * k x) (R.rot t).measurableEmbedding).mpr (weighted_integrable hk hf hb)
  rw [← ho.integral_comp' (fun x ↦ f x * k x), ← integral_sub hfkt (weighted_integrable hkt hf hb)]
  have hmass : (∫ x in U, |k (R.rot t x)| ∂μ) ≤ s.B := by
    rw [ho.integral_comp' (fun x ↦ |k x|)]
    exact mass
  refine Scale.Err.setIntegral (g := fun x ↦ |k (R.rot t x)|) R.cap hkt.abs hmass (fun x hx ↦ ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((osc x hx).flip.bound) (abs_nonneg _)

variable [IsFiniteMeasure μ] [IsProbabilityMeasure ν]

theorem integrable_kernel (hk : IntegrableOn k U μ) (hk' : Measurable k) :
    Integrable (fun p : Θ × X ↦ k (R.rot p.1 p.2)) (ν.prod (μ.restrict U)) := by
  apply (integrable_prod_iff (hk'.comp R.meas).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun t ↦
      ((R.inv t).integrable_comp_emb (R.rot t).measurableEmbedding).mpr hk
  · have h : (fun t ↦ ∫ x in U, ‖k (R.rot t x)‖ ∂μ) =
        fun _ : Θ ↦ ∫ x in U, ‖k x‖ ∂μ :=
      funext fun t ↦ (R.inv t).integral_comp' (fun x ↦ ‖k x‖)
    simp only [Function.comp_apply]
    rw [h]
    exact integrable_const _

/-- The shell theorem for a density with small angular oscillation. We use
Fubini on the possibly singular kernel. For a central probe the circular
mean is zero. For an exterior probe it is the field of a unit point source. -/
theorem shell (hk : IntegrableOn k U μ) (hk' : Measurable k)
    (mass : (∫ x in U, |k x| ∂μ) ≤ s.B)
    (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C)
    (osc : ∀ t x, x ∈ U → s.Err i (f x - f (R.rot t x)))
    {c : ℝ} (mean : ∀ x ∈ U, (∫ t, k (R.rot t x) ∂ν) = c) :
    s.Err (i+1) ((∫ x in U, f x * k x ∂μ) - c * ∫ x in U, f x ∂μ) := by
  let h := fun t x ↦ f x * k (R.rot t x)
  have hi : Integrable (uncurry h) (ν.prod (μ.restrict U)) := by
    obtain ⟨C, hC⟩ := hb
    exact weighted_integrable (R.integrable_kernel hk hk') (hf.comp measurable_snd)
      ⟨C, fun p ↦ hC p.2⟩
  have avg : (∫ t, ∫ x in U, h t x ∂μ ∂ν) = c * ∫ x in U, f x ∂μ := by
    rw [integral_integral_swap hi, ← integral_const_mul]
    apply setIntegral_congr_fun R.cap
    intro x hx
    dsimp only [h]
    rw [integral_const_mul, mean x hx, mul_comm]
  have bound : s.Err (i+1) (∫ t, (∫ x in U, f x * k x ∂μ) - (∫ x in U, h t x ∂μ) ∂ν) :=
    Scale.Err.avg fun t ↦ R.turn t hk mass hf hb (osc t)
  have hj : Integrable (fun t ↦ ∫ x in U, h t x ∂μ) ν := hi.integral_prod_left
  rw [integral_sub (integrable_const _) hj,
    integral_const, show ν.real univ = 1 by simp, one_smul] at bound
  rw [← avg]
  exact bound

end Orbit

/-- Exact finite partition into disjoint caps and their complement. -/
theorem cap_partition {ι : Type*} [Fintype ι] (cap : ι → Set X)
    (hm : ∀ i, MeasurableSet (cap i)) (hd : Pairwise (Disjoint on cap))
    {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = (∑ i, ∫ x in cap i, f x ∂μ) + ∫ x in (⋃ i, cap i)ᶜ, f x ∂μ := by
  have h := integral_biUnion_finset (μ := μ) (f := f) Finset.univ (s := cap)
    (fun i _ ↦ hm i) (fun _ _ _ _ h ↦ hd h) (fun _ _ ↦ hf.integrableOn)
  simp only [Finset.mem_univ, iUnion_true] at h
  rw [← h, integral_add_compl (MeasurableSet.iUnion hm) hf]

end Laughlin
