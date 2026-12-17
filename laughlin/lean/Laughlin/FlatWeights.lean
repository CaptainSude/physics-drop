import Laughlin.OccupationFormula
import Laughlin.AxisRows

/-! # From binomial to Bargmann weights at fixed particle number -/
noncomputable section
namespace Laughlin.Rim
open Chart Finset
variable {n m q : ℕ}
open Filter Real
open scoped Topology

variable {j : ℕ} {pair : Bool}

open Jets

theorem weight_limit (j : ℕ) :
    Tendsto (fun q : ℕ ↦ wt q q j) atTop (𝓝 (flat j)) := by
  induction j with
  | zero => simp [wt,flat]
  | succ j ih =>
    have he := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (j:ℝ)
    have hv := (tendsto_const_nhds (x := (j:ℝ)+1)).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub he) (by norm_num)
    have ht : Tendsto (fun q : ℕ ↦ ratio q q (j+1)) atTop (𝓝 ((j:ℝ)+1)) := by
      rw [sub_zero,div_one] at hv
      refine hv.congr' ?_
      filter_upwards [eventually_gt_atTop j] with k hk
      have hp : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_le j).trans_lt hk
      change ((j:ℝ)+1)/(1-(j:ℝ)/k) = _
      rw [ratio,Nat.cast_succ,show (k:ℝ)+1-(j+1) = k-j by ring,
        ← div_self hp.ne']
      field_simp
    simpa [wt,flat,Nat.factorial_succ,mul_comm] using ih.mul ht

theorem weight_eq {e : Index n} (he : ∀ i, e i ≤ q) :
    volume (wt q q) e = (q:ℝ)^total e * volume (sphere q) e := by
  rw [volume,volume,total,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have hp : 0 < (q.choose (e i) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (he i))
  rw [sphere,← div_eq_mul_inv,eq_div_iff hp.ne',Axis.wt_choose (he i)]

namespace Table
variable (T : Table m n) {s : Finset (Index n)}
theorem sum_eq (hs : s ⊆ T.rows) (hq : flux n m ≤ q) :
    T.sumWeight s (wt q q) = (q:ℝ)^level m n * T.sumWeight s (sphere q) := by
  rw [sumWeight,sumWeight,mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [weight_eq (fun i ↦ (T.cap e (hs he) i).trans hq),T.sum _ (hs he)]
  ring

theorem sum_limit (s : Finset (Index n)) :
    Tendsto (fun q : ℕ ↦ T.sumWeight s (wt q q)) atTop (𝓝 (T.sumWeight s flat)) := by
  apply tendsto_finset_sum
  exact fun i _ ↦ Tendsto.const_mul _ (tendsto_finset_prod univ (fun j _ ↦ weight_limit (i j)))

theorem fraction_limit (L : Table m (n+2)) (pair : Bool) (j : ℕ) :
    Tendsto (fun q : ℕ ↦ L.fraction pair j (sphere q)) atTop (𝓝 (L.fraction pair j flat)) := by
  let s := L.selected pair j
  have he := ((L.sum_limit s).const_mul (factor pair n)).div (L.sum_limit L.rows) L.denominator.ne'
  apply he.congr'
  filter_upwards [eventually_ge_atTop (flux (n+2) m),eventually_gt_atTop 0] with q hq hp
  change (factor pair n * L.sumWeight s (wt q q)) / L.sumWeight L.rows (wt q q) = _
  rw [L.sum_eq (L.selected_subset _ _) hq,L.sum_eq (Subset.refl _) hq,mul_left_comm,
    mul_div_mul_left _ _ (pow_ne_zero _ (by positivity : (q:ℝ) ≠ 0))]
  rfl

end Table
end Laughlin.Rim
