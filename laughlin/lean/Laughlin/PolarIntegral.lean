import Laughlin.PolarL2

/-! # Every occupied sector has the same orbital norm up to the factorial -/
noncomputable section
namespace Laughlin.Occupied.Polar
open MeasureTheory Real Finset Chart
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {n m q k j : ℕ} {i l : Fin (q+1)} {w : Space (q+1)}
  {μ : Measure ℂ} (M : Rim.Moments μ q) (D : Rim.Radial μ)
open Tracer
variable [IsProbabilityMeasure μ]

theorem value_continuous (w : Space (q+1)) (n : ℕ) : Continuous (Cut.chart q n w) := by
  have h : Continuous (Cut.sites (m := n)) := by
    refine continuous_pi fun i ↦ continuous_pi fun b ↦ ?_
    cases b <;> simp [Cut.sites,Cut.site,Turn.pair] <;> fun_prop
  simp_rw [show Cut.chart q n w = (fun x ↦ Cut.sampleAt q (Cut.sites x) w)
    from funext fun x ↦ (Cut.affine_sample x w).symm]
  exact ((Cut.sample_continuous _ _).comp h).clm_apply continuous_const

theorem peel (t : ℂ) (y : Config n) (w : Space (q+1)) :
    Cut.chart _ (n+1) w (Fin.cons t y) =
      Cut.chart _ n (lower (curve q (Cut.site t)) w) y := Cut.at_front ..

include M D in
omit [IsProbabilityMeasure μ] in
theorem first_integral (hw : w ∈ sector _ n) :
    (∫⁻ t, ENNReal.ofReal (‖lower (curve q (Cut.site t)) w‖^2) ∂μ) =
      ENNReal.ofReal ((n:ℝ)*‖w‖^2) := by
  have hn := number w
  rw [(mem_sector ..).mp hw,real_inner_smul_right,real_inner_self_eq_norm_sq] at hn
  simp_rw [lower_apply]
  change (∫⁻ t, ENNReal.ofReal (‖∑ i, monomial i t • erase i w‖^2) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_metric M (fun i ↦ erase i w))
    (ae_of_all _ fun _ ↦ sq_nonneg _),parseval M D,hn]

include M D in
theorem norm_lintegral (hw : w ∈ sector _ n) :
    (∫⁻ y, ENNReal.ofReal (‖Cut.chart _ n w y‖^2) ∂configMeasure μ n) =
      ENNReal.ofReal ((n.factorial:ℝ)*‖w‖^2) := by
  induction n generalizing w with
  | zero =>
    have hh := (mem_sector ..).mp hw
    rw [Nat.cast_zero,zero_smul] at hh
    have he (y : Config 0) : ‖Cut.chart _ 0 w y‖ = ‖w‖ := vacuum_norm _ hh
    simp [he]
  | succ n ih =>
    rw [lintegral_cons (((value_continuous w (n+1)).norm.pow 2).measurable.ennreal_ofReal)]
    simp_rw [peel,ih (Cut.number_lower hw _),ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,first_integral M D hw,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← mul_assoc,Nat.factorial_succ,
      Nat.cast_mul (n+1) n.factorial,mul_comm _ (n.factorial:ℝ),ENNReal.ofReal_mul (by positivity)]

end Laughlin.Occupied.Polar
