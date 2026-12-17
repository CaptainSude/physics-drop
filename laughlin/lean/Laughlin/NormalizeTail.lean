import Laughlin.ExchangePlateau

/-! # Integration of the correction and the relative error in the normalization -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Guest
variable {L c A v r : ℝ}

theorem continuous_tail {f g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ u in atTop, ∀ v, u ≤ v → |f v - f u| ≤ g u) :
    ∃ a, ∀ᶠ u in atTop, |f u-a| ≤ g u := by
  have hc : CauchySeq (fun n : ℕ ↦ f n) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (h.and (hg.eventually_lt_const he)))
    refine ⟨n,fun i hi j hj ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total i j with h|h
    · rw [abs_sub_comm]; exact ((hn i hi).1 j (Nat.cast_le.mpr h)).trans_lt (hn i hi).2
    exact ((hn j hj).1 i (Nat.cast_le.mpr h)).trans_lt (hn j hj).2
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a,?_⟩
  filter_upwards [h] with u hu
  rw [abs_sub_comm]
  apply le_of_tendsto (ha.sub_const (f u)).abs
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop u)]
    with n hn
  exact hu n hn

theorem integrated_tail {f g : ℝ → ℝ} (h : Continuous g) (hh : Tail g 0)
    (h' : ∀ᶠ u in atTop, HasDerivAt f (g u) u) : ∃ a, Tail f a := by
  obtain ⟨c,A,hc,hA,he⟩ := hh
  obtain ⟨u,hu⟩ := eventually_atTop.mp (he.and h')
  have hb : ∀ᶠ x in atTop, ∀ y, x ≤ y → |f y - f x| ≤ scaleError (c/2) (radialCost c A) x := by
    filter_upwards [eventually_ge_atTop u,eventually_gt_atTop 0] with x hx hx'
    intro y hy
    have hd (z) (hz : z ∈ Set.uIcc x y) : HasDerivAt f (g z) z := by
      rw [Set.uIcc_of_le hy] at hz
      exact (hu z (hx.trans hz.1)).2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h.intervalIntegrable ..)]
    apply integrated_error hc hA hx' hy h
    exact fun z hz ↦ by simpa only [sub_zero] using (hu z (hx.trans hz.1)).1
  obtain ⟨a,ha⟩ := continuous_tail (radial_limit (half_pos hc) _) hb
  exact ⟨a,c/2,_,half_pos hc,radial_pos hc hA,ha⟩

end Laughlin.Split
