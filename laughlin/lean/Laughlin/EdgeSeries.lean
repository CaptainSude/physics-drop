import Laughlin.SummingRims

/-! # Summing local errors down through all particle sectors -/
noncomputable section
namespace Laughlin.Bulk
open Real
variable {c D : ℝ} {n m i p : ℕ}

def seriesCost (c : ℝ) (p : ℕ) := 2 * powerCost c (2*(p+2))

theorem seriesCost_pos (hc : 0 < c) (p) : 0 < seriesCost c p :=
  mul_pos (by norm_num) (powerCost_pos hc _)

theorem stair (hc : 0 < c) (hn : 1 ≤ n) (hi : n ≤ i) (p : ℕ) :
    exp (-c*√i)*(i:ℝ)^p ≤
      seriesCost c p * exp (-(c/2)*√n) * (1/i - 1/(i+1)) := by
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hn.trans hi
  have hp := zero_lt_one.trans_le hi'
  have h := reserve hc (sqrt_nonneg (i:ℝ)) (sqrt_le_sqrt (Nat.cast_le.mpr hi)) (2*(p+2))
  rw [pow_mul,sq_sqrt (by positivity),pow_add,← mul_assoc] at h
  have hh := mul_le_mul_of_nonneg_left
    (show (i:ℝ)*(i+1) ≤ 2*i^2 by nlinarith only [hi']) (show 0 ≤ exp (-c*√i)*(i:ℝ)^p by positivity)
  unfold seriesCost
  rw [show 1/(i:ℝ)-1/(i+1) = 1/(i*(i+1)) by field_simp; ring,
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [hh,h]

theorem downward (hc : 0 < c) (hD : 0 ≤ D) (hn : 1 ≤ n) (hm : n ≤ m) (f : ℕ → ℝ)
    (step : ∀ i, n ≤ i → i < m →
      |f (i+1)-f i| ≤ D*(exp (-c*√i)*(i:ℝ)^p)) :
    |f m - f n| ≤ D*seriesCost c p * exp (-(c/2)*√n) := by
  let A := D*seriesCost c p * exp (-(c/2)*√n)
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg hD (seriesCost_pos hc p).le) (exp_pos _).le
  suffices |f m-f n| ≤ A*(1/n-1/m) from this.trans
    (mul_le_of_le_one_right ha ((sub_le_self _ (by positivity)).trans (by
      rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hn))))
  induction hm with
  | refl => simp
  | @step i hi ih =>
    have hh := ih (fun j hj h ↦ step _ hj (Nat.lt_succ_of_lt h))
    have hp := (step i hi (Nat.lt_succ_self _)).trans (mul_le_mul_of_nonneg_left (stair hc hn hi p) hD)
    rw [Nat.cast_succ]
    unfold A at *
    linarith only [hh,hp,abs_sub_le (f (i+1)) (f i) (f n)]

end Laughlin.Bulk

