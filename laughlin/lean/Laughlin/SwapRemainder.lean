import Laughlin.SwapTaylor

/-! # An exponential moment pays for truncation -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

open Strips

theorem taylor_error (k : ℕ) (x : ℝ) :
    |exp x - approx k x| ≤ exp (2*|x|)/2^k := by
  have ht : Tendsto (fun j ↦ approx j x) atTop (𝓝 (exp x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat
  apply le_of_tendsto (ht.sub_const (approx k x)).abs
  filter_upwards [eventually_ge_atTop k] with j hj
  unfold approx
  rw [← sum_sdiff_eq_sub (range_mono hj),le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity : 0 ≤ (2:ℝ)^k)).trans
  rw [sum_mul]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2*|x|) j)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show (range j \ range k) ⊆ range j from sdiff_subset) (fun _ _ _ ↦ by positivity))
  apply sum_le_sum
  intro i hi
  have hik := le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp hi).2)
  rw [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg i.factorial : (0:ℝ) ≤ i.factorial),div_mul_eq_mul_div,mul_pow,mul_comm]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hik) (by positivity))
    (by positivity)

def clip (r x : ℝ) := max (-r) (min x r)

theorem clipped (h : |s| + k ≤ r) (x : ℝ) :
    |s+clip r x| ≤ |s+x| ∧ (s+clip r x = s+x ∨ (k:ℝ) ≤ |s+x|) := by
  have hr := (show 0 ≤ |s|+(k:ℝ) by positivity).trans h
  unfold clip
  rcases lt_or_ge x (-r) with hx|hx
  · rw [min_eq_left (by linarith),max_eq_left hx.le,abs_of_nonpos (by linarith [le_abs_self s]),
      abs_of_nonpos (by linarith [le_abs_self s])]
    exact ⟨by linarith,Or.inr (by linarith [le_abs_self s])⟩
  rcases le_or_gt x r with he|he
  · rw [min_eq_left he,max_eq_right hx]
    exact ⟨le_rfl,Or.inl rfl⟩
  rw [min_eq_right he.le,max_eq_right (by linarith),abs_of_nonneg (by linarith [neg_le_abs s]),
    abs_of_nonneg (by linarith [neg_le_abs s])]
  exact ⟨by linarith,Or.inr (by linarith [neg_le_abs s])⟩

theorem replace {x y : ℝ} (h : |y| ≤ |x|) (he : y = x ∨ (k:ℝ) ≤ |x|) :
    |exp x - approx k y| ≤ 3 * exp (2*|x|)/2^k := by
  have hf : |exp x - exp y| ≤ 2 * exp (2*|x|)/2^k := by
    rcases he with rfl|hk
    · rw [sub_self,abs_zero]; positivity
    have h₀ : (2:ℝ)^k ≤ exp |x| := by
      calc
        _ ≤ (exp 1)^k := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
        _ ≤ _ := by rw [← exp_nat_mul,mul_one]; exact exp_le_exp.mpr hk
    apply (abs_sub ..).trans
    rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),le_div_iff₀ (by positivity),
      two_mul |x|,exp_add]
    apply (mul_le_mul (add_le_add (exp_le_exp.mpr (le_abs_self x))
      (exp_le_exp.mpr ((le_abs_self y).trans h))) h₀ (by positivity) (by positivity)).trans_eq
    ring
  apply (abs_sub_le _ (exp y) _).trans
  have ht := (taylor_error k y).trans
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ 2))) (by positivity))
  exact (add_le_add hf ht).trans_eq (by ring)

end Laughlin.Swap

