import Laughlin.ComparisonDomain

/-! # Strong compactness in the same moving weight -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Real Filter Set
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m p : ℕ}
  {ρ : Y → Y → ℝ} {S : Sobolev ν m} {W w : Y → ℝ} {F : ℕ → Y → ℝ}
  {c D K A : ℝ} {u v : Y → ℂ}

theorem diff_estimate (a b : ℂ) : ‖a-b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  linarith only [h,sq_nonneg (‖a‖ - ‖b‖)]

theorem diff_int (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hmu : Measurable u) (hmv : Measurable v)
    (hu : Integrable (fun x ↦ w x * ‖u x‖^2) ν) (hv : Integrable (fun x ↦ w x * ‖v x‖^2) ν) :
    Integrable (fun x ↦ w x * ‖u x-v x‖^2) ν := by
  apply ((hu.add hv).const_mul 2).mono'
    (hm.mul ((hmu.sub hmv).norm.pow_const 2)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn x) (sq_nonneg _)),
    ← mul_add,mul_left_comm (2:ℝ) (w x)]
  exact mul_le_mul_of_nonneg_left (diff_estimate ..) (hn _)

theorem basic_diff (hu : S.h1 u) (hv : S.h1 v) :
    Integrable (fun x ↦ ‖u x-v x‖^2) ν := by
  simpa only [one_mul] using diff_int (w := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)
    (S.meas hu) (S.meas hv) ((S.basic hu).const_mul 1) ((S.basic hv).const_mul 1)

theorem split_tail (H : Window ν ρ p W c D K w) (hw : Measurable W)
    (hu : S.Domain w u) (hv : S.Domain w v) (j : ℕ) :
    (∫ x, w x * ‖u x - v x‖^2 ∂ν) ≤
      D*j * (∫ x, ‖u x-v x‖^2 ∂ν) + 2 * ((∫ x in {x | (j:ℝ) < W x}, w x*‖u x‖^2 ∂ν) +
        ∫ x in {x | (j:ℝ) < W x}, w x*‖v x‖^2 ∂ν) := by
  let T := {x | (j:ℝ) < W x}
  have hm : MeasurableSet T := measurableSet_lt measurable_const hw
  have hf := diff_int H.meas (fun _ ↦ (H.positive _).le) (S.meas hu.regular) (S.meas hv.regular)
    hu.state hv.state
  have hd := (basic_diff hu.regular hv.regular).const_mul (D*j)
  have hu' := hu.state.indicator hm
  have hv' := hv.state.indicator hm
  have h := (hu'.add hv').const_mul 2
  have he := integral_add hd h
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_const_mul,integral_add hu' hv',integral_indicator hm,
    integral_indicator hm] at he
  apply le_trans _ (le_of_eq he)
  apply integral_mono_ae hf (hd.add h)
  have hD := zero_le_one.trans H.factor
  filter_upwards [H.high] with x hx
  simp only [Pi.add_apply]
  by_cases ht : x ∈ T
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_add,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (diff_estimate ..) (H.positive _).le
  rw [indicator_of_notMem ht,indicator_of_notMem ht,add_zero,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right
    (hx.trans (mul_le_mul_of_nonneg_left (le_of_not_gt ht) hD)) (sq_nonneg _)

theorem strong [IsFiniteMeasure ν] (P : S.Green ρ p) (G : Chain ν ρ p W c D K F)
    {a : ℕ → Y → ℂ} (hu : ∀ k, S.Domain (F k) (a k)) (hv : S.Domain W v)
    (hA : ∀ k, S.total (F k) (a k) ≤ A)
    (hl : Tendsto (fun k ↦ ∫ x, ‖a k x-v x‖^2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, F k x * ‖a k x-v x‖^2 ∂ν) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    apply Eventually.of_forall
    intro k
    exact hε.trans_le (integral_nonneg fun x ↦ mul_nonneg ((G.terms k).positive x).le (sq_nonneg _))
  intro ε hε
  obtain ⟨j,hj⟩ := uniform_tail P G.space G.reference (max A (D*S.total W v))
    (by linarith : 0 < ε/8)
  have ht := hl.const_mul (D*j)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (by linarith : 0 < ε/2)] with k hk
  have H := G.terms k
  have hd := H.transportDomain hv
  have ha := hj _ H _ (hu k) ((hA k).trans (le_max_left ..))
  have hb := hj _ H _ hd ((H.graph hv).trans (le_max_right ..))
  apply (split_tail H G.reference.meas (hu k) hd j).trans_lt
  linarith only [hk,ha,hb]

end Laughlin.Weighted
