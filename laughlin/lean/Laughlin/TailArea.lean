import Laughlin.MagneticLength

/-!
# Uniform area bounds for the fourth-power tail

The majorizing profile has an elementary integral in the squared
half chord. The total bill is at most four per marked point.
-/
noncomputable section
namespace Laughlin.Sphere
open Tracer Tracer.Plasma Tracer.Six MeasureTheory Real Set Finset Filter
open Transport

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {n m : ℕ} {ℓ : ℝ}

theorem tail_integrable {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, 1 ≤ f x) (n : ℕ) :
    Integrable (fun x ↦ tail (f x)) (volumeN μ n) :=
  Integrable.of_bound (measurable_const.div (hf.pow_const 4)).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (tail_nonneg _)]; exact tail_le (hb _))

theorem profile_tail (U : Units n ℓ) {r : ℝ} (hr : 0 ≤ r) :
    tail (max 1 (r/ℓ)) ≤ 4 * profile (16*n) (r^2) := by
  have hl := U.pos
  rw [tail,profile,show (16:ℝ)*n/16 = n by ring,U.area,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 1+(r/ℓ)^2 ≤ 2*(max 1 (r/ℓ))^2 := by
    have ha := pow_le_pow_left₀ (div_nonneg hr hl.le) (le_max_right 1 (r/ℓ)) 2
    linarith only [ha,show 1 ≤ (max 1 (r/ℓ))^2 from one_le_pow₀ (le_max_left ..)]
  linarith only [pow_le_pow_left₀ (by positivity) h 2]

variable (G : SphereArea μ d) (U : Units n ℓ)
include G U

theorem depth_mass (a : X) :
    (∫ x, tail (depth d ℓ a x) ∂volumeN μ n) ≤ 4 := by
  have hm : Measurable (square d a) := (G.area a).meas.pow_const 2
  have hf : Measurable (profile (16*n)) := by unfold profile; fun_prop
  have hg : Integrable (fun x ↦ profile (16*n) (square d a x)) (volumeN μ n) := by
    apply Integrable.of_bound (hf.comp hm).aestronglyMeasurable 1
    refine Eventually.of_forall fun x ↦ ?_
    rw [Function.comp_apply,profile,square,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (by positivity)
  have ht := tail_integrable (μ := μ) (depth_meas G ℓ a) (fun _ ↦ le_max_left ..) n
  apply (integral_mono ht (hg.const_mul 4) (fun x ↦ profile_tail U ((G.area a).nn x))).trans
  rw [integral_const_mul,volumeN,integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    ← integral_map hm.aemeasurable hf.aestronglyMeasurable,uniform_square G,
    profile_int (by positivity),← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

variable [NeZero m]

theorem all_mass (A : Fin m → X) :
    (∫ x, tail (depthAll d ℓ A x) ∂volumeN μ n) ≤ 4*m := by
  have ht := tail_integrable (μ := μ) (depthAll_meas G ℓ A) (fun _ ↦ le_max_left ..) n
  have hg i := tail_integrable (μ := μ) (depth_meas G ℓ (A i)) (fun _ ↦ le_max_left ..) n
  have he x : tail (depthAll d ℓ A x) ≤ ∑ i, tail (depth d ℓ (A i) x) := by
    obtain ⟨i,hi⟩ := at_closest d A x
    rw [depthAll,hi]
    exact single_le_sum (f := fun j ↦ tail (depth d ℓ (A j) x)) (fun _ _ ↦ tail_nonneg _) (mem_univ i)
  apply (integral_mono ht (integrable_finset_sum _ (fun i _ ↦ hg i)) he).trans
  rw [integral_finset_sum _ (fun i _ ↦ hg i)]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ ↦ depth_mass G U (A i))

end Laughlin.Sphere
