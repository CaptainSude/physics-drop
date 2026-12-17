import Laughlin.RealSeries

/-! # The three strict crossings persist at fixed radii in the planar limit -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

def beta (q : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  if u = 0 then 0 else q-u*Guest.slope f u

@[simp] theorem beta_zero : beta q f 0 = 0 := if_pos rfl

def Overshoots (q : ℝ) (f : ℝ → ℝ) := ∃ u v w, q/3 < u ∧ u < v ∧ v < w ∧
  q/3 < Guest.deficit 1 f u ∧ 1 < f v ∧ q < beta q f w

namespace MagneticLimit

variable (L : MagneticLimit q F f) (P : ∀ x, 0 < x → 0 < f x)
include L P

theorem crossing : ∃ u, q/3 < u ∧ q/3 < Guest.deficit 1 f u := by
  have hq := (L.laws 0).charge
  obtain ⟨M,hM,h⟩ := ((eventually_gt_atTop 0).and
    (L.sum_rule.2.2.eventually (lt_mem_nhds (by positivity : 0 < q/18)))).exists
  by_contra! hn
  have he : ∀ x ∈ Icc (0:ℝ) M, excess 1 (q/3) f x ≤ 0 := by
    intro x hx
    apply sub_nonpos.mpr
    have hl : Guest.deficit 1 f x ≤ 1*x := by
      rcases hx.1.eq_or_lt with hz|hp
      · rw [← hz,Guest.deficit,intervalIntegral.integral_same,sub_zero]
      exact (sub_lt_self _ (intervalIntegral.integral_pos hp L.smooth.continuous.continuousOn
        (fun y hy ↦ (P y hy.1).le) ⟨x,⟨hp.le,le_rfl⟩,P _ hp⟩)).le
    exact le_min hl ((le_or_gt x (q/3)).elim (fun hh ↦ hl.trans (by rwa [one_mul])) (hn x))
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (g := fun _ ↦ 0) hM.le
    ((excess_cont L.smooth.continuous 1 (q/3)).intervalIntegrable ..) intervalIntegrable_const he
  rw [intervalIntegral.integral_zero] at hh
  exact h.not_ge hh

theorem ordered : Overshoots q f := by
  have hq := (L.laws 0).charge
  obtain ⟨u,hu,hd⟩ := L.crossing P
  have hp := (by positivity : 0 < q/3).trans hu
  obtain ⟨M,hM,hm⟩ := ((eventually_gt_atTop u).and
    (L.sum_rule.2.1.eventually (gt_mem_nhds hd))).exists
  have he := half_pos (sub_pos.mpr hm)
  obtain ⟨v,hv,hv'⟩ := after_overshoot (b := 1) L.smooth.continuous hp hM he (by linarith only [hm])
  have h : 1 < f v := (lt_add_of_pos_right _ (div_pos he (hp.trans hM))).trans hv'
  obtain ⟨T,hT,ht⟩ := ((eventually_gt_atTop v).and
    (L.sum_rule.1.eventually (gt_mem_nhds h))).exists
  have hvp := hp.trans hv.1
  have htp := hvp.trans hT
  have hh := log_lt_log (P _ htp) ht
  have hε := half_pos (sub_pos.mpr hh)
  obtain ⟨w,hw,hw'⟩ := descent hvp hT (fun x hx ↦ P _ (hvp.trans_le hx.1))
    (fun x _ ↦ L.smooth x) hε (by linarith only [hh])
  have hwp := hvp.trans hw.1
  refine ⟨u,v,w,hu,hv.1,hw.1,hd,h,?_⟩
  rw [beta,if_neg hwp.ne']
  have hhx := (mul_neg_of_pos_of_neg hwp
    (hw'.trans (neg_neg_of_pos (div_pos hε htp))))
  linarith only [hhx]

end MagneticLimit
end Laughlin.Rim
