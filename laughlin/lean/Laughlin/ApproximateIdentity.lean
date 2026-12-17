import Laughlin.Average

/-!
# Passing from ordinary to weighted approximation

With an A₁ weight a bounded part of the data pays the integral of the
weight on a small set. Its complement pays the weighted tail of the data.
No assumption is made about boundedness of the averaging operators on
the weighted space.
-/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Set Real
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
  {ρ : Y → Y → ℝ} {p : ℕ} {W w f g : Y → ℝ} {c D K C r M B : ℝ}

variable (G : Space ν ρ p) (H : Window ν ρ p W c D K w)
include G H

theorem transfer_estimate (hr : 0 < r) (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hm : Measurable g) (hi : Integrable g ν) (hn : ∀ x, 0 ≤ g x)
    (hw : Integrable (fun x ↦ w x * g x) ν)
    (hf : Integrable f ν) (hf' : Integrable (fun x ↦ w x * f x) ν) (hp : ∀ x, 0 ≤ f x)
    (he : ∀ᵐ x ∂ν, f x ≤ C * (g x + average ν ρ p r g x)) :
    ∫ x, w x * f x ∂ν ≤ B * (∫ x, f x ∂ν) + C *
      ((∫ x in {x | B < w x}, w x * g x + w x * M ∂ν) +
        K * ∫ x in {x | M < g x}, w x * g x ∂ν) := by
  let U := {x | B < w x}
  let V := {x | M < g x}
  let q := V.indicator g
  have hU : MeasurableSet U := measurableSet_lt measurable_const H.meas
  have hV : MeasurableSet V := measurableSet_lt measurable_const hm
  have hq (x) : 0 ≤ q x := indicator_nonneg (fun _ _ ↦ hn _) _
  have eq : (fun x ↦ w x * q x) = V.indicator (fun x ↦ w x * g x) :=
    funext fun _ ↦ (indicator_mul_right ..).symm
  have hq' : Integrable (fun x ↦ w x * q x) ν := by rw [eq]; exact hw.indicator hV
  obtain ⟨hj,hj'⟩ := average_bound G H hr (hm.indicator hV) hq hq'
  have hh : Integrable (fun x ↦ w x * g x + w x*M) ν := hw.add (H.int.mul_const M)
  have ht := (hh.indicator hU).add hj
  have hb := integral_add (hf.const_mul B) (ht.const_mul C)
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_const_mul,integral_add (hh.indicator hU) hj,
    integral_indicator hU] at hb
  rw [eq,integral_indicator hV] at hj'
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj') hC))
  apply le_trans _ hb.le
  apply integral_mono_ae hf' ((hf.const_mul B).add (ht.const_mul C))
  filter_upwards [he] with x hx
  simp only [Pi.add_apply]
  have hwp := (H.positive x).le
  by_cases hx' : x ∈ U
  · rw [indicator_of_mem hx']
    apply le_add_of_nonneg_of_le (mul_nonneg hB (hp _))
    apply (mul_le_mul_of_nonneg_left hx hwp).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [mul_add,add_assoc,← mul_add (w x) M]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (clip G hr hM hm hi x) hwp)
  rw [indicator_of_notMem hx',zero_add]
  apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_of_not_gt hx') (hp _))
  exact mul_nonneg hC (mul_nonneg hwp (div_nonneg (integral_nonneg hq) (pow_pos hr _).le))

theorem transfer_limit {a : ℕ → Y → ℝ} (hC : 0 ≤ C)
    (hm : Measurable g) (hi : Integrable g ν) (hn : ∀ x, 0 ≤ g x)
    (hw : Integrable (fun x ↦ w x * g x) ν)
    (hf : ∀ j, Integrable (a j) ν) (hf' : ∀ j, Integrable (fun x ↦ w x * a j x) ν)
    (hp : ∀ j x, 0 ≤ a j x)
    (he : ∀ j, ∃ r, 0 < r ∧ ∀ᵐ x ∂ν, a j x ≤ C * (g x + average ν ρ p r g x))
    (hl : Tendsto (fun j ↦ ∫ x, a j x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, w x * a j x ∂ν) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h ↦ Eventually.of_forall fun j ↦ h.trans_le
    (integral_nonneg fun x ↦ mul_nonneg (H.positive _).le (hp j x)),?_⟩
  intro ε hε
  have hε' := div_pos hε (by norm_num : (0:ℝ) < 3)
  have h₁ := ((tail_zero hm hw).const_mul K).const_mul C
  simp only [mul_zero] at h₁
  obtain ⟨M,hM⟩ := (h₁.eventually_lt_const hε').exists
  have hh : Integrable (fun x ↦ w x * g x + w x * M) ν := hw.add (H.int.mul_const _)
  have h₂ := (tail_zero H.meas hh).const_mul C
  rw [mul_zero] at h₂
  obtain ⟨B,hB⟩ := (h₂.eventually_lt_const hε').exists
  have h₃ := hl.const_mul (B:ℝ)
  rw [mul_zero] at h₃
  filter_upwards [h₃.eventually_lt_const hε'] with j hj
  obtain ⟨r,hr,hr'⟩ := he j
  apply (transfer_estimate G H hr (Nat.cast_nonneg M) (Nat.cast_nonneg B) hC
    hm hi hn hw (hf j) (hf' j) (hp j) hr').trans_lt
  linarith only [hM,hB,hj]

end Laughlin.Weighted
