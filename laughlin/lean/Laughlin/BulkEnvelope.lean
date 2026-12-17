import Laughlin.BulkZoom

/-! # One spatial rate for translations and clustering -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset Rim Split Chart Filter
open scoped RealInnerProductSpace Topology
variable {C g η r d M a b c x y : ℝ} {n m N : ℕ}

def nearRate (C g η : ℝ) := Pole.rate (speed C) g (depth C g η/2)
def cutRate (C g : ℝ) := Pole.rate (speed C+1) g (1/4)
def common (C g η : ℝ) :=
  min (depth C g η/2) (min (nearRate C g η / 2) (cutRate C g))
def amp (C g η : ℝ) :=
  2*edgeFee C g η + Pole.cost (speed C+1) g * (32*C) +
    2*√(Pole.cost (speed C) g * (edgeFee C g η + 4))

def allowance (C g η M d : ℝ) := amp C g η*M*exp (-common C g η*d)

variable (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η)
include hc hg hs

theorem common_pos : 0 < common C g η := by
  have hv : 0 < speed C := (envelope hc).velocity
  have he := depth_pos hc hg hs
  exact lt_min (by positivity)
    (lt_min (half_pos (Pole.rate_pos hv hg (by positivity)))
      (Pole.rate_pos (by positivity) hg (by norm_num)))

theorem amp_pos : 0 < amp C g η := by
  have hu := zero_lt_one.trans_le hc
  have hv : 0 < speed C := (envelope hc).velocity
  have he := edgeFee_pos hc hg hs
  have hp := Pole.cost_pos (show 0 < speed C + 1 by positivity) hg
  unfold amp
  positivity

theorem drift_bound (hm : 1 ≤ M) (hd : 0 ≤ d) (hn : d ≤ √n) :
    driftCost C g η n ≤ allowance C g η M d/2 := by
  have hu := zero_lt_one.trans_le hc
  have hv : 0 < speed C := (envelope hc).velocity
  have he := edgeFee_pos hc hg hs
  have hp := Pole.cost_pos (show 0 < speed C + 1 by positivity) hg
  have hj := depth_pos hc hg hs
  have ha : edgeFee C g η*2 ≤ amp C g η*M := by
    apply le_trans _ (le_mul_of_one_le_right (amp_pos hc hg hs).le hm)
    unfold amp
    rw [mul_comm]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  unfold driftCost allowance
  rw [le_div_iff₀ (by norm_num),mul_right_comm]
  apply mul_le_mul ha (exp_le_exp.mpr _) (exp_pos _).le
    (mul_nonneg (amp_pos hc hg hs).le (zero_le_one.trans hm))
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul (min_le_left _ _) hn hd (by positivity))

theorem leakage_bound (hd : 0 ≤ d) (hx : d ≤ x) :
    √(leakage C g η x) ≤
      √(Pole.cost (speed C) g * (edgeFee C g η + 4)) * exp (-common C g η*d) := by
  have hv : 0 < speed C := (envelope hc).velocity
  have hp := Pole.cost_pos hv hg
  have he := edgeFee_pos hc hg hs
  have hu := common_pos hc hg hs
  have hf : 2*common C g η*d ≤ nearRate C g η*x := by
    have hi : common C g η ≤ nearRate C g η / 2 :=
      le_trans (min_le_right ..) (min_le_left ..)
    exact mul_le_mul (by linarith) hx hd (by linarith)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity),sq,← exp_add,leakage,Pole.attenuation,mul_right_comm]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  unfold nearRate at hf
  linarith only [hf]

end Laughlin.Bulk

