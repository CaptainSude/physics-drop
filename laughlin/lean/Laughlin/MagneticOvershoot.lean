import Laughlin.SurplusLimit

/-! # A uniform lower bound on the overshoot at bounded magnetic distance -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
variable {C U ε : ℝ} {g : ℕ → ℝ → ℝ}

theorem localize (L : Laws 3 q N f) (h : background 3 q N ≤ 2)
    (hM : M ∈ Ioo (0:ℝ) (N:ℝ))
    (ha : q/36 < ∫ x in 0..M, excess (background 3 q N) (q/3) f x) :
    ∃ u ∈ Ioc (q/6) M, q/3 + q/(36*M) < deficit (background 3 q N) f u := by
  let b := background 3 q N
  let ε := q/(36*M)
  have hq := L.charge
  have hm := hM.1
  have he : 0 < ε := by unfold ε; positivity
  have hx : ∃ u ∈ Icc (0:ℝ) M, ε < excess b (q/3) f u := by
    by_contra! H
    have HH := intervalIntegral.integral_mono_on (μ := volume) hm.le
      ((excess_cont L.regular b (q/3)).intervalIntegrable ..) intervalIntegrable_const H
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      show M*ε = q/36 by unfold ε; field_simp] at HH
    exact (not_le.mpr ha) HH
  obtain ⟨u,hu,hd⟩ := hx
  have hp : 0 < u := hu.1.lt_of_ne (by
    intro e
    rw [← e,excess,deficit,mul_zero,intervalIntegral.integral_same,sub_zero,
      min_eq_left (by positivity),sub_zero] at hd
    exact he.not_gt hd)
  have hl := L.below_line ⟨hp,hu.2.trans hM.2.le⟩ b
  have hs : q/3 < b*u := by
    by_contra! he'
    rw [excess,min_eq_left he'] at hd
    linarith only [he,hd,hl]
  rw [excess,min_eq_right hs.le] at hd
  exact ⟨u,⟨by unfold b at hs; linarith only [hs,mul_le_mul_of_nonneg_right h hp.le],hu.2⟩,
    (add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hd)⟩

theorem fixed_overshoot (H : MagneticTail q g) (L : ∀ n, Laws 3 q (n+1) (g n)) :
    ∃ M δ : ℝ, 1 ≤ M ∧ 0 < δ ∧ ∀ᶠ n in atTop,
      ∃ u ∈ Ioc (q/6) M, q/3+δ < deficit (background 3 q (n+1)) (g n) u := by
  have hq := (L 0).charge
  obtain ⟨M,hM,ha⟩ := fixed_area H L
  have hm := zero_lt_one.trans_le hM
  refine ⟨M,q/(36*M),hM,by positivity,?_⟩
  filter_upwards [ha,(background_limit q).eventually_le_const (by norm_num : (1:ℝ)<2)]
    with n hn hb
  exact localize (L n) hb ⟨hm,hn.1⟩ hn.2

end Laughlin.Guest
