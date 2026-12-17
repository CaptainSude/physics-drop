import Laughlin.PolarStep

/-! # The cost of the entire outer region -/
noncomputable section
namespace Laughlin.Rim
open Transport Real Filter Finset
open scoped Topology

variable {C g : ℝ} {n k : ℕ}

def exponent (C g : ℝ) := (min 1 (Pole.rate (speed C) g 1))/4
def pref (C g : ℝ) := 8*C + Pole.cost (speed C) g * (16*C^4)
def fee (C g : ℝ) := (16*2^7*pref C g)*powerCost (exponent C g) 16
def remainder (C g : ℝ) (n : ℕ) := fee C g * exp (-(exponent C g/2)*√n) / n

variable (hC : 1 ≤ C) (hg : 0 < g)
include hC hg

theorem positive : 0 < exponent C g :=
  div_pos (lt_min zero_lt_one (Pole.rate_pos (envelope hC).velocity hg zero_lt_one)) (by norm_num)

theorem pref_pos : 0 < pref C g := by
  have h : 0 < Pole.cost (speed C) g := Pole.cost_pos (envelope hC).velocity hg
  have := zero_lt_one.trans_le hC
  unfold pref; positivity

theorem fee_pos : 0 < fee C g :=
  mul_pos (mul_pos (by norm_num) (pref_pos hC hg)) (powerCost_pos (positive hC hg) 16)

theorem remainder_nn (n) : 0 ≤ remainder C g n :=
  div_nonneg (mul_nonneg (fee_pos hC hg).le (exp_pos _).le) (Nat.cast_nonneg _)

theorem decay (x : ℝ) (hx : 0 ≤ x) :
    stepCost C g (x/4) ≤ pref C g * exp (-(exponent C g)*x) := by
  have hp := zero_le_one.trans hC
  have h : 0 < Pole.cost (speed C) g := Pole.cost_pos (envelope hC).velocity hg
  rw [stepCost,pref,add_mul,Pole.attenuation,mul_right_comm (Pole.cost _ _) _ (16*C^4)]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
    unfold exponent
    linarith only [mul_le_mul_of_nonneg_right
      (min_le_left (1:ℝ) (Pole.rate (speed C) g 1)) hx]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  unfold exponent
  linarith only [mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (Pole.rate (speed C) g 1)) hx]

theorem reserve_sixteen (hn : 1 ≤ n) :
    charge C g n * (n*((n:ℝ)+1)) ≤ fee C g * exp (-(exponent C g/2)*√n) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (n:ℝ) + 1 ≤ 2*n := by linarith
  have ht := pref_pos hC hg
  rw [charge,mul_right_comm _ (stepCost ..)]
  apply le_trans (mul_le_mul_of_nonneg_left (decay hC hg √n (sqrt_nonneg _)) (by positivity))
  rw [fee,mul_assoc (16*2^7*pref C g)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reserve (positive hC hg) (sqrt_nonneg (n:ℝ))
    le_rfl 16) (by positivity))
  rw [show √n^16 = (n:ℝ)^8 by rw [show 16 = 2*8 by decide, pow_mul,sq_sqrt (Nat.cast_nonneg _)]]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 7)
    (show 0 ≤ 16*n*pref C g*exp (-exponent C g*√n) by positivity)
  linarith only [he]

theorem decrement (hn : 1 ≤ n) :
    charge C g n + remainder C g (n+1) ≤ remainder C g n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := reserve_sixteen hC hg hn
  have he := exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith))
    (neg_nonpos.mpr (half_pos (positive hC hg)).le))
  rw [remainder,remainder,Nat.cast_succ]
  apply le_trans (add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (fee_pos hC hg).le) (by positivity : 0 ≤ (n:ℝ)+1)) _)
  field_simp
  rw [show -(exponent C g / 2)*√n = -(exponent C g * √n / 2) by ring] at h
  linarith only [h]


theorem remainder_zero : Tendsto (remainder C g) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := fee C g) (f := (atTop : Filter ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.div_atTop tendsto_natCast_atTop_atTop) (remainder_nn hC hg) ?_
  intro i
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_of_le_one_right (fee_pos hC hg).le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos (positive hC hg)).le)
      (sqrt_nonneg _)))

theorem telescope (f : ℕ → ℝ) (hn : 1 ≤ n) (hk : n ≤ k)
    (step : ∀ i, n ≤ i → i < k → |f (i+1) - f i| ≤ charge C g i) :
    |f k - f n| ≤ remainder C g n := by
  suffices |f k - f n| + remainder C g k ≤ remainder C g n from
    (le_add_of_nonneg_right (remainder_nn hC hg k)).trans this
  induction hk with
  | refl => simp
  | @step i hi ih =>
    have ht := ih (fun j hj h ↦ step _ hj (Nat.lt_succ_of_lt h))
    have hs := step _ hi (Nat.lt_succ_self _)
    linarith only [ht,hs,decrement hC hg (hn.trans hi),abs_sub_le (f (i+1)) (f i) (f n)]

end Laughlin.Rim
