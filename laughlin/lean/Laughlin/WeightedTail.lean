import Laughlin.LocalColumns

/-! # Uniform bounds on two angular derivatives from the radial estimate -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}
variable {L : ℝ} {c : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E]
  {u : ℕ → E}

def frequency (a : ℝ) (k : ℕ) := 2*(k:ℝ) - a
def allowance (L s b : ℝ) := (2+b)^2 * √(roof L (8*s))
def series (L s b : ℝ) (k : ℕ) := allowance L s b * (1/2)^k

theorem frequency_le (h : |a| ≤ b) (k) :
    |frequency a k| ≤ (2+b)*2^k := by
  have hk : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have ht := le_mul_of_one_le_right ((abs_nonneg _).trans h)
    (one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2))
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ))]
  linarith only [ht,h,hk]

theorem allowed (h : |a| ≤ b) (hj : j ≤ 2) (k) :
    |frequency a k| ^ j ≤ (2+b)^2 * 4^k := by
  have hd : 0 ≤ b := (abs_nonneg _).trans h
  have hg : 1 ≤ 2+b := by linarith
  have he : 1 ≤ (2+b)*2^k := one_le_mul_of_one_le_of_one_le hg (one_le_pow₀ (by norm_num))
  apply (pow_le_pow_left₀ (abs_nonneg _) (frequency_le h k) j).trans
  apply (pow_le_pow_right₀ he hj).trans_eq
  rw [mul_pow,← pow_mul,Nat.mul_comm k 2,pow_mul]
  norm_num

theorem geometric (h : controlled L c) (hu : ∀ k, ‖u k‖^2 = c k)
    (hs : 0 ≤ s) (k) :
    s^k * ‖u k‖ ≤ √(roof L (8*s)) * (1/8)^k := by
  have ht : ‖u k‖ * (8*s)^k ≤ √(roof L (8*s)) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,hu,← pow_mul,mul_comm k 2]
    exact h _ (by positivity) k
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1/8:ℝ)^k))
  rw [mul_assoc,← mul_pow,show 8*s*(1/8) = s by ring,mul_comm]

theorem angular_bound (h : controlled L c) (hu : ∀ k, ‖u k‖^2 = c k)
    (hs : 0 ≤ s) (ha : |a| ≤ b) (hj : j ≤ 2) (k) :
    |frequency a k|^j * (s^k * ‖u k‖) ≤ series L s b k := by
  apply (mul_le_mul (allowed ha hj k) (geometric h hu hs k) (by positivity) (by positivity)).trans
  unfold series allowance
  rw [mul_mul_mul_comm,← mul_pow]
  norm_num

theorem sum_series (L s b) : Summable (series L s b) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

theorem tail_index (L s b) (he : 0 < ε) :
    ∃ k : ℕ, ∀ n ≥ k, ∑ j ∈ Ico k n, series L s b j ≤ ε := by
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp (sum_series L s b).tendsto_sum_tsum_nat.cauchySeq ε he
  refine ⟨k,fun n hn ↦ ?_⟩
  rw [sum_Ico_eq_sub _ hn]
  have ht := hk n hn k le_rfl
  rw [Real.dist_eq] at ht
  exact (le_abs_self _).trans ht.le

end Laughlin.Droplet
