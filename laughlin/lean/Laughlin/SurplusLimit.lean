import Laughlin.ChargeTail

/-! # Limit of the integrated excess and localization of a positive fraction -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
variable {C U ε : ℝ} {g : ℕ → ℝ → ℝ}

theorem growth : Tendsto (fun n : ℕ ↦ (↑(n+1:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

theorem background_limit (q : ℝ) :
    Tendsto (fun n ↦ background 3 q (n+1)) atTop (𝓝 1) := by
  simpa only [background,add_zero] using
    (((growth.const_mul_atTop (by norm_num : (0:ℝ)<3)).const_div_atTop q).const_add 1)

theorem surplus_limit (q : ℝ) : Tendsto (fun n ↦ surplus 3 q (n+1)) atTop (𝓝 (q/18)) := by
  have hl := (growth.const_div_atTop q).const_add 3
  have hr := (growth.const_div_atTop (q-1)).const_add 3
  have h := (tendsto_const_nhds (x := q)).div ((hl.const_mul 2).mul hr) (by norm_num)
  rw [show (2:ℝ)*(3+0)*(3+0) = 18 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  have hn : (↑(n+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [surplus]
  rw [show (3:ℝ)-2 = 1 by norm_num,mul_one]
  rw [show (3:ℝ)*↑(n+1:ℕ)+q+2-3 = 3*↑(n+1:ℕ)+(q-1) by ring]
  rw [show 2*(3+q/↑(n+1:ℕ))*(3+(q-1)/↑(n+1:ℕ)) =
      2*(3*↑(n+1:ℕ)+q)*(3*↑(n+1:ℕ)+(q-1))/(↑(n+1:ℕ):ℝ)^2 by field_simp,
    div_div_eq_mul_div,mul_comm q]

theorem full_area_limit (L : ∀ n, Laws 3 q (n+1) (g n)) :
    Tendsto (fun n ↦ ∫ u in 0..↑(n+1:ℕ), excess (background 3 q (n+1)) (q/3) (g n) u)
      atTop (𝓝 (q/18)) := by
  simp_rw [fun n ↦ (L n).identity]
  exact surplus_limit q

theorem fixed_area (H : MagneticTail q g) (L : ∀ n, Laws 3 q (n+1) (g n)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, M < (↑(n+1:ℕ):ℝ) ∧
      q/36 < ∫ x in 0..M, excess (background 3 q (n+1)) (q/3) (g n) x := by
  have hq := (L 0).charge
  obtain ⟨c,C,U,hc,hC,hU,h⟩ := H.recovery L
  obtain ⟨M,hM,ht⟩ := ((eventually_ge_atTop U).and
    ((radial_limit (half_pos (half_pos hc)) (radialCost (c/2) (radialCost c C))).eventually
      (gt_mem_nhds (by positivity : 0 < q/72)))).exists
  refine ⟨M,hU.trans hM,?_⟩
  filter_upwards [h,growth.eventually (eventually_gt_atTop M),
    (full_area_limit L).eventually (lt_mem_nhds (by linarith only [hq] : q/24 < q/18))]
    with n hN hn he
  refine ⟨hn,?_⟩
  have hf := excess_cont (L n).regular (background 3 q (n+1)) (q/3)
  have hd := (abs_le.mp (hN.area_tail ⟨hM,hn.le⟩)).2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 M)
    (hf.intervalIntegrable M ↑(n+1:ℕ))] at he
  linarith only [hd,ht,he]

end Laughlin.Guest
