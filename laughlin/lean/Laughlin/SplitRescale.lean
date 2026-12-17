import Laughlin.SplitCoordinates

/-! # Flat limit at a fixed number of particles -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open Jets

theorem score_eq (hq : flux n 2 ≤ q) (k) :
    score n k (wt q q) = (q:ℝ)^(level 2 n-2*k)*score n k (sphere q) := by
  rw [score,score,mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [weight_eq (fun i ↦ ((column n k).cap e he i).trans hq),(column n k).sum _ he]
  ring

theorem rescale (hq : flux n 2 ≤ q) (k t) :
    coeff n k (wt q q) (q*t) = coeff n k (sphere q) t := by
  by_cases hk : n < k
  · rw [coeff_past hk,coeff_past hk]
  have hp : (q:ℝ) ≠ 0 := by exact_mod_cast (by unfold flux at hq; omega : q ≠ 0)
  have he : 2*k + (level 2 n-2*k) = level 2 n := by rw [level_two]; omega
  rw [coeff,score_eq hq,denominator,(table 2 n).sum_eq (Subset.refl _) hq,
    mul_pow,mul_mul_mul_comm,← pow_add,he,mul_div_mul_left _ _ (pow_ne_zero _ hp)]
  rfl

theorem flux_limit : Tendsto (fun N ↦ flux N 2) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ show n ≤ flux n 2 by unfold flux; omega) tendsto_id

theorem spin_scale : Tendsto (fun N ↦ (flux N 2:ℝ)*length N) atTop (𝓝 (3/4)) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1/4:ℝ)
  have ht := (tendsto_const_nhds (x := (3/4:ℝ))).sub h
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he : (flux n 2:ℝ)+1 = 3*(n:ℝ) := by exact_mod_cast flux_two hn
  change 3/4-1/4/(n:ℝ) = (flux n 2:ℝ)*length n
  rw [length,eq_sub_of_add_eq he]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp

theorem score_limit (n k) :
    Tendsto (fun q ↦ score n k (wt q q)) atTop (𝓝 (score n k flat)) := by
  exact tendsto_finset_sum _ fun e _ ↦ Tendsto.const_mul _
    (tendsto_finset_prod univ fun i _ ↦ weight_limit (e i))

theorem fixed (n k) :
    Tendsto (fun N ↦ spin n N k) atTop (𝓝 (gaussian n k)) := by
  let T := table 2 n
  have h := ((spin_scale.pow (2*k)).mul ((score_limit n k).comp flux_limit)).div
    ((T.sum_limit T.rows).comp flux_limit) T.denominator.ne'
  apply h.congr'
  filter_upwards [eventually_ge_atTop n] with N hn
  exact rescale (by unfold flux; omega : flux n 2 ≤ flux N 2) k (length N)

end Laughlin.Split
