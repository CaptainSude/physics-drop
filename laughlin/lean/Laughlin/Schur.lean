import Laughlin.WeightedGreen

/-! # A localized Schur estimate with the same weight on both sides -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Real Set Function

variable {Y : Type*} [MeasurableSpace Y] {ν σ : Measure Y} [IsFiniteMeasure ν]
  {ρ : Y → Y → ℝ} {p : ℕ} {w W g f : Y → ℝ} {c D K r B : ℝ}

theorem columns [IsFiniteMeasure σ] {F : Y → Y → ℝ} {b : Y → ℝ}
    (hm : Measurable (uncurry F)) (hn : ∀ y x, 0 ≤ F y x) (hi : Integrable b ν)
    (he : ∀ᵐ y ∂ν, Integrable (F y) σ ∧ ∫ x, F y x ∂σ ≤ b y) :
    Integrable (uncurry F) (ν.prod σ) ∧
    (∫ x, ∫ y, F y x ∂ν ∂σ) ≤ ∫ y, b y ∂ν := by
  have hi' : Integrable (uncurry F) (ν.prod σ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨he.mono fun _ h ↦ h.1,hi.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    filter_upwards [he] with y hy
    simp only [uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hn ..)]
    rw [abs_of_nonneg (integral_nonneg (hn y))]
    exact hy.2
  rw [← integral_integral_swap hi']
  exact ⟨hi',integral_mono_ae hi'.integral_prod_left hi (he.mono fun _ h ↦ h.2)⟩

theorem aefinite (G : Space ν ρ p) (hm : Measurable g)
    (hi : Integrable g ν) (hn : ∀ x, 0 ≤ g x) :
    ∀ᵐ x ∂ν, Integrable (fun y ↦ ray ρ p x y * g y) ν := by
  let F := fun y x ↦ ray ρ p y x * g y
  have h : Integrable (uncurry F) (ν.prod ν) := by
    refine (columns (F := F) (G.meas_ray.mul (hm.comp measurable_fst))
      (fun y x ↦ mul_nonneg (ray_pos ..).le (hn y)) (hi.const_mul (kernelCost p)) ?_).1
    apply Eventually.of_forall
    intro y
    obtain ⟨ha,hb⟩ := G.ray_total y
    refine ⟨ha.mul_const _,?_⟩
    unfold F
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hb (hn y)
  filter_upwards [h.prod_left_ae] with x hx
  apply hx.congr
  exact Eventually.of_forall fun y ↦ by simp only [uncurry_apply_pair,F,ray,G.symm y x]

theorem schur (G : Space ν ρ p) (H : Window ν ρ p W c D K w) (hi : Integrable W ν)
    (hr : 0 < r) (hr' : r ≤ 1) (U : Set Y) (hb : 0 ≤ B)
    (hm : Measurable g) (hn : ∀ y, 0 ≤ g y)
    (hf : Integrable (fun x ↦ w x * f x) ν) (hg : Integrable (fun y ↦ w y * g y) ν)
    (h : ∀ᵐ x ∂ν, f x ≤ B * ∫ y, ray ρ p x y * g y ∂ν) :
    (∫ x in U, w x * f x ∂ν) ≤
      B * price p c D K r (∫ x in U, W x ∂ν) * ∫ y, w y * g y ∂ν := by
  let P := price p c D K r (∫ x in U, W x ∂ν)
  let F := fun y x ↦ (w x * ray ρ p y x) * g y
  have fm : Measurable (uncurry F) :=
    ((H.meas.comp measurable_snd).mul G.meas_ray).mul (hm.comp measurable_fst)
  have fn (y x) : 0 ≤ F y x :=
    mul_nonneg (mul_nonneg (H.positive _).le (ray_pos ..).le) (hn _)
  have fe : ∀ᵐ y ∂ν, Integrable (F y) (ν.restrict U) ∧
      (∫ x in U, F y x ∂ν) ≤ P * (w y * g y) := by
    filter_upwards [localized G H hi hr hr' U] with y hy
    refine ⟨hy.1.mul_const _,?_⟩
    unfold F
    rw [integral_mul_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy.2 (hn _)
  obtain ⟨fi,fb⟩ := columns fm fn (hg.const_mul P) fe
  rw [integral_const_mul] at fb
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left fb hb)
  rw [← integral_const_mul]
  apply integral_mono_ae hf.integrableOn (fi.integral_prod_right.const_mul _)
  filter_upwards [ae_restrict_of_ae h] with x hx
  change w x * f x ≤ B * ∫ y, (w x * ray ρ p y x) * g y ∂ν
  have he (y) : ray ρ p y x = ray ρ p x y := by rw [ray,ray,G.symm]
  simp_rw [he,mul_assoc (w x)]
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (H.positive _).le

end Laughlin.Weighted

