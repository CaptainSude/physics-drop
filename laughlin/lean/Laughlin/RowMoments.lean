import Laughlin.RowDifferences

/-! # Dimension-free moment bounds in each Clebsch–Gordan row -/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def budget : ℕ → ℝ
  | 0 => 2
  | k+1 => 2*2^(2*k+2) + price k * budget k

theorem budget_pos (k) : 0 < budget k := by
  induction k with
  | zero => norm_num [budget]
  | succ k ih => rw [budget]; exact add_pos (by positivity) (mul_pos (price_pos k) ih)

theorem recurrence (hq : 1 ≤ q) (k b) :
    moment q b (k+1) ≤ 2^(2*k+2)*moment q b 0 + b*price k*moment q b k := by
  have he : (∑ i ∈ range (b+1), mass q b i * (jump b i * test k (jump b i))) =
      moment q b (k+1) - 2^(2*k+2)*moment q b 0 := by
    rw [moment,moment,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [test,show 2*(k+1)+2 = 2*k+2+1+1 by omega,pow_succ _ (2*k+2+1)]
    ring
  have h := integration hq b (test k)
  rw [he] at h
  have hh := sum_le_sum (s := range (b+1)) (fun i hi ↦
    compare_jumps hq (Nat.le_of_lt_succ (mem_range.mp hi)) k)
  rw [← mul_sum,← h] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q:ℝ))).mp
  unfold moment at *
  linarith only [hh]

theorem flux_pos (hq : 1 ≤ q) (hb : 1 ≤ b) (h : b < 2*q) : 0 < flux q b :=
  nonzero hq hb h

theorem moments (hq : 1 ≤ q) (hb : 1 ≤ b) (k : ℕ) :
    moment q b k ≤ budget k * (b:ℝ)^k * flux q b := by
  have hf : 0 ≤ flux q b := mul_nonneg (Nat.cast_nonneg _) (bin_nn ..)
  induction k with
  | zero => simp [budget,second hq hb]
  | succ k ih =>
    apply (recurrence hq k b).trans
    rw [second hq hb,budget,add_mul,add_mul]
    apply add_le_add
    · have h : 1 ≤ (b:ℝ)^(k+1) := one_le_pow₀ (by exact_mod_cast hb)
      exact (le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^(2*k+2)*(2*flux q b) by positivity) h).trans_eq
        (by ring)
    apply (mul_le_mul_of_nonneg_left ih (mul_nonneg (Nat.cast_nonneg _) (price_pos k).le)).trans_eq
    ring

/-- Signed coefficients. The actual column only uses i < b-i. -/
def cg (q b i : ℕ) := jump b i * √(mass q b i / flux q b)

theorem weighted (hq : 1 ≤ q) (hb : 1 ≤ b) (h : b < 2*q) (k : ℕ) :
    ∑ i ∈ range (b+1), cg q b i ^ 2 * jump b i ^ (2*k) ≤ budget k * (b:ℝ)^k := by
  have hf := flux_pos hq hb h
  rw [← mul_le_mul_iff_left₀ hf, sum_mul]
  refine le_trans (le_of_eq (b := moment q b k) ?_) (moments hq hb k)
  refine sum_congr rfl fun i _ ↦ ?_
  rw [cg,mul_pow,sq_sqrt (div_nonneg (mass_nn ..) hf.le),pow_add]
  field_simp

end Laughlin.Deletion
