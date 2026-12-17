import Laughlin.MagneticLimit

/-! # Integrated densities on fixed magnetic discs -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

namespace MagneticLimit
variable (L : MagneticLimit q F f)
include L

theorem positive : 0 < q := (L.laws 0).charge

theorem zero : f 0 = 0 := by
  have h := L.point (u := 0) le_rfl
  simp_rw [fun n ↦ (L.laws n).zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem integrate (hM : 0 ≤ M) {h : ℝ → ℝ} (hh : Continuous h) :
    Tendsto (fun n ↦ ∫ x in 0..M, h x * F n x) atTop (𝓝 (∫ x in 0..M, h x * f x)) := by
  have hf := L.smooth.continuous
  let H := fun x ↦ |h x| * (|f x|+1)
  have hc : Continuous H := hh.abs.mul (hf.abs.add continuous_const)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence H _
    _ (hc.intervalIntegrable 0 M)
  · refine ae_of_all _ fun x hx ↦ ?_
    rw [uIoc_of_le hM] at hx
    exact (L.point hx.1.le).const_mul _
  · exact Eventually.of_forall fun n ↦ (hh.mul (L.laws n).regular).aestronglyMeasurable
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (L.compact M) 1 zero_lt_one] with n hn
  refine ae_of_all _ fun x hx ↦ ?_
  rw [uIoc_of_le hM] at hx
  have hi := hn x ⟨hx.1.le,hx.2⟩
  rw [Real.dist_eq] at hi
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((by linarith only [abs_sub_abs_le_abs_sub (F n x) (f x),abs_sub_comm (F n x) (f x),hi]) :
      |F n x| ≤ |f x|+1) (abs_nonneg _)

theorem density_mass (hM : 0 ≤ M) :
    Tendsto (fun n ↦ ∫ x in 0..M, F n x) atTop (𝓝 (∫ x in 0..M, f x)) := by
  simpa only [one_mul] using L.integrate hM (continuous_const (y := (1:ℝ)))

theorem charge (hu : 0 ≤ u) : Tendsto
    (fun n ↦ Guest.deficit (Guest.background 3 q (n+1)) (F n) u) atTop (𝓝 (Guest.deficit 1 f u)) :=
  ((background_limit q).mul_const u).sub (L.density_mass hu)

theorem area (hM : q/3 < M) : Tendsto
    (fun n ↦ ∫ x in 0..M, excess (Guest.background 3 q (n+1)) (q/3) (F n) x)
      atTop (𝓝 (∫ x in 0..M, excess 1 (q/3) f x)) := by
  have hp : 0 < q/3 := div_pos L.positive (by norm_num)
  have hM' := hp.trans hM
  have he n : q/3 / Guest.background 3 q (n+1) ∈ Ioo (0:ℝ) M :=
    ⟨div_pos hp (L.laws n).bg,(div_le_self hp.le (L.laws n).lower).trans_lt hM⟩
  have hb := background_limit q
  have ht := (hb.mul_const (M^2)).div_const 2
  have hv := (L.density_mass hM'.le).const_mul M
  have hw := L.integrate hM'.le continuous_id'
  have hk := (tendsto_const_nhds (x := (q/3)^2)).div (hb.const_mul 2) (by norm_num)
  have hi := tendsto_const_nhds (x := q/3*M) (f := (atTop : Filter ℕ))
  simp_rw [fun n ↦ integrated (L.laws n).regular (L.laws n).bg (he n),
    integrated L.smooth.continuous zero_lt_one
      (show q/3/1 ∈ Ioo (0:ℝ) M by rw [div_one]; exact ⟨hp,hM⟩)]
  exact ((ht.sub hv).add hw).sub (hi.sub hk)

end MagneticLimit
end Laughlin.Rim
