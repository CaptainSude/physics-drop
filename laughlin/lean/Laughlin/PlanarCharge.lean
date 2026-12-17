import Laughlin.LimitIntegrals

/-! # Recovering the guest-charge sum rule with no lost mass at infinity -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

def Tail (h : ℝ → ℝ) (b : ℝ) := ∃ c C, 0 < c ∧ 0 < C ∧
  ∀ᶠ u in atTop, |h u - b| ≤ scaleError c C u

theorem Tail.limit {h : ℝ → ℝ} {b : ℝ} (H : Tail h b) :
    Tendsto h atTop (𝓝 b) := by
  obtain ⟨r,K,hr,_,ht⟩ := H
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht,(radial_limit hr K).eventually_lt_const he] with x hx h'
  rw [Real.dist_eq]
  exact hx.trans_lt h'

def accumulated (q : ℝ) (f : ℝ → ℝ) (M : ℝ) := ∫ x in 0..M, excess 1 (q/3) f x

namespace MagneticLimit
variable (L : MagneticLimit q F f)
include L

theorem tails : Tail f 1 ∧ Tail (Guest.deficit 1 f) (q/3) ∧
    Tail (accumulated q f) (q/18) := by
  obtain ⟨c,C,U,hc,hC,hU,h⟩ := L.tail.recovery L.laws
  have hp := radial_pos hc hC
  refine ⟨⟨c,C,hc,hC,?_⟩,⟨c/2,_,half_pos hc,hp,?_⟩,
    ⟨c/2/2,_,half_pos (half_pos hc),radial_pos (half_pos hc) hp,?_⟩⟩
  · filter_upwards [eventually_ge_atTop U] with x hx
    apply le_of_tendsto ((L.point (zero_le_one.trans (hU.trans hx))).sub
      (background_limit q)).abs
    filter_upwards [h,growth.eventually (eventually_ge_atTop x)] with n hn hnx
    exact hn.decay _ ⟨hx,hnx⟩
  · filter_upwards [eventually_ge_atTop U] with x hx
    apply le_of_tendsto ((L.charge (zero_le_one.trans (hU.trans hx))).sub
      (tendsto_const_nhds (x := q/3))).abs
    filter_upwards [h,growth.eventually (eventually_ge_atTop x)] with n hn hnx
    exact hn.charge_tail ⟨hx,hnx⟩
  filter_upwards [eventually_ge_atTop U,eventually_gt_atTop (q/3)] with x hx hx'
  rw [abs_sub_comm]
  apply le_of_tendsto ((full_area_limit L.laws).sub (L.area hx')).abs
  filter_upwards [h,growth.eventually (eventually_ge_atTop x)] with n hn hnx
  have hf := excess_cont (L.laws n).regular (Guest.background 3 q (n+1)) (q/3)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 x)
    (hf.intervalIntegrable x ↑(n+1:ℕ)),add_sub_cancel_left]
  exact hn.area_tail ⟨hx,hnx⟩

theorem sum_rule :
    Tendsto f atTop (𝓝 1) ∧ Tendsto (Guest.deficit 1 f) atTop (𝓝 (q/3)) ∧
    Tendsto (accumulated q f) atTop (𝓝 (q/18)) :=
  ⟨L.tails.1.limit,L.tails.2.1.limit,L.tails.2.2.limit⟩

end MagneticLimit
end Laughlin.Rim
