import Laughlin.MagneticIntegral

/-! # Uniform control of the charge deficit and of the area beyond a cutoff -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
variable {C U ε : ℝ} {g : ℕ → ℝ → ℝ}

structure Recovery (q : ℝ) (N : ℕ) (f : ℝ → ℝ) (c C U : ℝ) : Prop
    extends Laws 3 q N f where
  rate : 0 < c
  cost : 0 < C
  onset : 1 ≤ U
  past : q/3 ≤ U
  decay : ∀ u ∈ Icc U (N:ℝ), |f u-background 3 q N| ≤ scaleError c C u

theorem MagneticTail.recovery (h : MagneticTail q g) (L : ∀ n, Laws 3 q (n+1) (g n)) :
    ∃ c C U, 0 < c ∧ 0 < C ∧ 1 ≤ U ∧ ∀ᶠ n in atTop, Recovery q (n+1) (g n) c C U := by
  obtain ⟨c,C,U,hc,hC,hU,e⟩ := h
  refine ⟨c,C,max U (q/3),hc,hC,hU.trans (le_max_left ..),?_⟩
  filter_upwards [e] with n hn
  exact ⟨L n,hc,hC,hU.trans (le_max_left ..),le_max_right ..,fun x hx ↦
    hn x ⟨(le_max_left ..).trans hx.1,hx.2⟩⟩

namespace Recovery
variable (H : Recovery q N f c C U)
include H

theorem charge_tail (hu : u ∈ Icc U (N:ℝ)) :
    |deficit (background 3 q N) f u-q/3| ≤ scaleError (c/2) (radialCost c C) u := by
  rw [← H.endpoint,abs_sub_comm,deficit_difference H.regular]
  refine integrated_error H.rate H.cost (zero_lt_one.trans_le (H.onset.trans hu.1)) hu.2
    (continuous_const.sub H.regular) ?_
  intro x hx
  rw [abs_sub_comm]
  exact H.decay x ⟨hu.1.trans hx.1,hx.2⟩

theorem excess_tail (hu : u ∈ Icc U (N:ℝ)) :
    |excess (background 3 q N) (q/3) f u| ≤ scaleError (c/2) (radialCost c C) u := by
  have he : q/3 ≤ background 3 q N * u :=
    (H.past.trans hu.1).trans (le_mul_of_one_le_left
      (zero_le_one.trans (H.onset.trans hu.1)) H.lower)
  rw [excess,min_eq_right he]
  exact H.charge_tail hu

theorem area_tail (hu : u ∈ Icc U (N:ℝ)) :
    |∫ x in u..↑N, excess (background 3 q N) (q/3) f x| ≤
      scaleError (c/2/2) (radialCost (c/2) (radialCost c C)) u :=
  integrated_error (half_pos H.rate) (radial_pos H.rate H.cost)
    (zero_lt_one.trans_le (H.onset.trans hu.1)) hu.2 (excess_cont H.regular _ _)
    (fun _ hx ↦ H.excess_tail ⟨hu.1.trans hx.1,hx.2⟩)

end Recovery
end Laughlin.Guest
