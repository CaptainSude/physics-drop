import Laughlin.BulkEnvelope

/-! # A simultaneous reference estimate for two samples -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset Rim Split Chart Filter
open scoped RealInnerProductSpace Topology
variable {C g η r d M a b c x y : ℝ} {n m N : ℕ}

variable (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η) (hm : 1 ≤ M) (hd : 0 ≤ d)
include hc hg hs hm hd

theorem decor_bound (hx : d ≤ x) : decor C g η x d M ≤ allowance C g η M d := by
  have hu := zero_lt_one.trans_le hc
  have hv : 0 < speed C := (envelope hc).velocity
  have he := edgeFee_pos hc hg hs
  have hp := Pole.cost_pos (show 0 < speed C + 1 by positivity) hg
  have hi : common C g η ≤ cutRate C g :=
    le_trans (min_le_right ..) (min_le_right ..)
  have hh : exp (-cutRate C g*d) ≤ exp (-common C g η*d) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hi) hd)
  have ht := zero_le_one.trans hm
  unfold decor
  apply (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    hh hp.le) (show 0 ≤ Cut.fee C M by unfold Cut.fee; positivity))
    (mul_le_mul_of_nonneg_left (leakage_bound hc hg hs hd hx) (by norm_num : (0:ℝ) ≤ 2))).trans
  let L := 2*√(Pole.cost (speed C) g * (edgeFee C g η+4)) * exp (-common C g η*d)
  have hl : 0 ≤ L := by unfold L; positivity
  have hf := le_mul_of_one_le_right hl hm
  have hi' : 0 ≤ 2*edgeFee C g η * M * exp (-common C g η*d) := by positivity
  unfold L at hf
  unfold allowance amp Cut.fee
  linarith only [hf,hi']

theorem Zoom.bound (Z : Zoom C g η n m x y)
    (hn : 1 ≤ n) (hi : 1 ≤ m) (hs₁ : d ≤ √n) (hs₂ : d ≤ √m) :
    |x-y| ≤ allowance C g η M d := by
  exact (Z.move hg hs hn hi).trans ((add_le_add (drift_bound hc hg hs hm hd hs₁)
    (drift_bound hc hg hs hm hd hs₂)).trans_eq (add_halves _))

theorem PairZoom.bound (Z : PairZoom C g η d M n a b c) (hn : 1 ≤ n) (hr : d ≤ √n) :
    |c-a*b| ≤ allowance C g η M d :=
  (Z.decay hg hs hn hd hm).trans (decor_bound hc hg hs hm hd hr)

end Laughlin.Bulk

