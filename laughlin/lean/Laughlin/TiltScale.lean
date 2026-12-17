import Laughlin.TiltBudget

/-! # A mesoscopic comparison with polynomial input costs -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

open Bulk
variable {C g η D A : ℝ}

def pace (C g η δ : ℝ) := min (log 2) (common C g η * δ) / 24

theorem pace_positive (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η) (hd : 0 < δ) :
    0 < pace C g η δ :=
  div_pos (lt_min (log_pos (by norm_num)) (mul_pos (common_pos hc hg hs) hd)) (by norm_num)

theorem eventual_gate (hr : 0 < r) (A : ℝ) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, A*(k:ℝ)^p ≤ gate r k := by
  have h := (exp_fall (half_pos hr) (|A| * powerCost r p)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_le_const zero_lt_one] with k hk
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg (Nat.cast_nonneg _) _))
  rw [gate,← mul_le_mul_iff_left₀ (exp_pos (-(r*(k:ℝ)))),← exp_add,
    add_neg_cancel,exp_zero,← neg_mul]
  apply le_trans _ hk
  rw [mul_assoc,mul_comm ((k:ℝ)^p)]
  exact (mul_le_mul_of_nonneg_left
    (reserve hr (Nat.cast_nonneg k) le_rfl p) (abs_nonneg A)).trans_eq (mul_assoc ..).symm

theorem small_gate (C g η δ : ℝ) (k : ℕ) : gate (pace C g η δ) k ^24 ≤ 2^k := by
  unfold gate
  rw [← exp_nat_mul,← log_le_log_iff (by positivity) (by positivity),log_exp,log_pow]
  push_cast
  have hi : pace C g η δ * 24 ≤ log 2 := by
    unfold pace
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact min_le_left ..
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

theorem pay_distance (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η)
    (hD : δ*(k:ℝ)^2 ≤ D) (hm : 1 ≤ M) (ha : amp C g η ≤ gate (pace C g η δ) k)
    (hu : M ≤ gate (pace C g η δ) k) :
    allowance C g η M D * gate (pace C g η δ) k ^(24*k) ≤ gate (pace C g η δ) k ^2 := by
  have hp := amp_pos hc hg hs
  have hq := common_pos hc hg hs
  have he : pace C g η δ * 24 ≤ common C g η * δ := by
    unfold pace
    rw [div_mul_cancel₀ _ (by norm_num)]
    exact min_le_right ..
  have ht : exp (-common C g η * D) * gate (pace C g η δ) k ^(24*k) ≤ 1 := by
    unfold gate
    rw [← exp_nat_mul,← exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hD hq.le,
      mul_le_mul_of_nonneg_right he (sq_nonneg (k:ℝ))]
  unfold allowance
  rw [mul_assoc,sq]
  exact (mul_le_of_le_one_right (mul_nonneg hp.le (zero_le_one.trans hm)) ht).trans
    (mul_le_mul ha hu (zero_le_one.trans hm) (hp.le.trans ha))

end Laughlin.Swap

