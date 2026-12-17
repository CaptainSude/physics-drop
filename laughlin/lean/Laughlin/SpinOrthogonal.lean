import Laughlin.SpinIntegrals

/-! # Orthogonality of absolute spinor monomials -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
open Tracer Tracer.Six
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def field (B : Axes μ d R) (a : X) (q i : ℕ) (x : X) :=
  B.v a x ^ i * h d a x ^ (q-i)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem field_le (B : Axes μ d R) (a q i x) : ‖field B a q i x‖ ≤ 1 := by
  rw [field,norm_mul,norm_pow,norm_pow,B.norm,Axes.h_norm]
  exact mul_le_one₀ (pow_le_one₀ ((B.area.area a).nn _) (B.area.unit _ _)) (by
    exact pow_nonneg (height_nn _) _) (pow_le_one₀ (height_nn _) (height_le _))

omit [IsProbabilityMeasure ν] in
theorem finite_field (B : Axes μ d R) (a q i j) :
    Integrable (fun x ↦ field B a q i x * conj (field B a q j x)) μ := by
  have hm (i) : Measurable (field B a q i) :=
    ((B.meas a).pow_const _).mul ((B.h_meas a).pow_const _)
  apply Integrable.of_bound ((hm i).mul ((show Continuous (fun w : ℂ ↦ conj w) by fun_prop).measurable.comp (hm j))).aestronglyMeasurable 1
  exact Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (field_le ..) (norm_nonneg _) (field_le ..)

omit [IsProbabilityMeasure ν] in
theorem diagonal_field (B : Axes μ d R) (a) (hi : i ≤ q) :
    (∫ x, field B a q i x * conj (field B a q i x) ∂μ) =
      (↑(((q:ℝ)+1)⁻¹ * sphere q i):ℂ) := by
  have hh (x) : field B a q i x * conj (field B a q i x) =
      (↑(square d a x ^ i * (1-square d a x)^(q-i)):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,field,norm_mul,norm_pow,norm_pow,
      B.norm,Axes.h_norm,mul_pow,← pow_mul,← pow_mul,mul_comm i 2,mul_comm (q-i) 2,
      pow_mul,pow_mul (height _),height_sq ((B.area.area a).nn _) (B.area.unit _ _)]
    rfl
  simp_rw [hh]
  have hm : Measurable (square d a) := (B.area.area a).meas.pow_const 2
  have hf : Measurable (fun x : ℝ ↦ x^i*(1-x)^(q-i)) := by fun_prop
  rw [integral_complex_ofReal,← beta_weight hi,← uniform_square B.area a,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
theorem unit_phase (R : Angle ν) (hz : ‖z‖ = 1) : ∃ t, R.p t = z := by
  obtain ⟨t,_⟩ := (ae_of_all ν (fun _ ↦ True.intro)).exists
  obtain ⟨e,_,he⟩ := R.spin (z/R.p t) (by rw [norm_div,hz,R.unit,div_one])
  exact ⟨e t,(he t).trans (div_mul_cancel₀ _ (R.ne t))⟩

theorem off_field (B : Axes μ d R) (a) (hi : i ≤ q) (hj : j ≤ q) (hne : i ≠ j) :
    (∫ x, field B a q i x * conj (field B a q j x) ∂μ) = 0 := by
  obtain ⟨t,ht⟩ := unit_phase R (root_norm q)
  let f := fun x ↦ field B a q i x * conj (field B a q j x)
  have hh : (∫ x, f x ∂μ) = cross i j (root q) * (∫ x, f x ∂μ) := by
    rw [← integral_const_mul,← (B.preserve a t).integral_comp' f]
    apply integral_congr_ae
    filter_upwards [square_ae B.area a] with x hx
    have h₀ : d a x < 1 := by have := hx.2; unfold square at this; nlinarith
    dsimp only [f,field,cross,h]
    rw [B.dist,B.phase a t x h₀,ht,mul_pow,mul_pow,map_mul,map_mul,map_mul]
    ring
  exact (mul_eq_zero.mp (show (cross i j (root q) - 1) * (∫ x, f x ∂μ) = 0
    by rw [sub_mul,one_mul,← hh,sub_self])).resolve_left (sub_ne_zero.mpr (cross_ne hi hj hne))

end Laughlin.Split
