import Laughlin.RadialCeiling

/-! # Growth of the even and odd pinning terms on compact intervals -/
noncomputable section
namespace Laughlin.Split
open Finset Real Chart
variable {n k i j q N : ℕ} {s t R u : ℝ}

def reach (R : ℝ) := 2*(1+R)

theorem reach_pos (hR : 0 ≤ R) : 0 < reach R := by unfold reach; positivity

theorem power_diff (hs : s ∈ Set.Icc (0:ℝ) R) (ht : t ∈ Set.Icc (0:ℝ) s) (k : ℕ) :
    |s^k - t^k| ≤ (s-t)*reach R^k := by
  have hp := sub_nonneg.mpr ht.2
  have hh := reach_pos (hs.1.trans hs.2)
  have he : t ≤ reach R := by unfold reach; linarith only [ht.2,hs.1,hs.2]
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    have hy : |s^(k+1) - t^(k+1)| = s * |s^k-t^k| + (s-t)*t^k := by
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 ht.2 _)),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 ht.2 _)),pow_succ,pow_succ]
      ring
    have hz := add_le_add (mul_le_mul_of_nonneg_left ih hs.1)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 he k) hp)
    rw [hy,pow_succ]
    exact hz.trans (by
      have hl : s+1 ≤ reach R := by unfold reach; linarith only [hs.1,hs.2]
      linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hp (pow_nonneg hh.le k))])

theorem weighted_power (hs : s ∈ Set.Icc (0:ℝ) R) (hi : i ≤ 1) (j : ℕ) :
    |s^j| * (↑(i+2*j:ℕ):ℝ) ≤ 2 * reach R^j := by
  have hh : (↑(i+2*j:ℕ):ℝ) ≤ 2 * (2:ℝ)^j := by
    exact_mod_cast (by have := Nat.lt_two_pow_self (n := j); omega : i+2*j ≤ 2*2^j)
  rw [abs_of_nonneg (pow_nonneg hs.1 _),reach,mul_pow]
  apply (mul_le_mul (pow_le_pow_left₀ hs.1 (by linarith only [hs.2] : s ≤ 1+R) j)
    hh (Nat.cast_nonneg _) (by have := hs.1.trans hs.2; positivity)).trans_eq
  ring

theorem factorial_sum (hq : 1 ≤ q) (ht : 0 ≤ t) (hm : q*t ≤ 1) (hi : i ≤ 1)
    (hR : 0 ≤ R) : ∑ j ∈ range (q+1), reach R^j * mult q t i j ≤ exp (reach R) := by
  have hp := reach_pos hR
  apply le_trans _ (sum_le_exp_of_nonneg hp.le (q+1))
  exact sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (mult_le hi hq ht hm j)
    (pow_nonneg hp.le _)).trans_eq (by ring)

end Laughlin.Split
