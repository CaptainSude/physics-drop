import Laughlin.GuestPositive

/-! # Mass and first moment in the area variable u -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}
variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] in
theorem radial_integral (G : SphereArea μ d) (a : X) {f : ℝ → ℝ}
    (hf : Measurable f) (n : ℕ) :
    (∫ x, f (↑(n+1:ℕ)*square d a x) ∂volumeN μ (n+1)) =
      ∫ u in 0..↑(n+1:ℕ), f u := by
  have hm : Measurable (square d a) := (G.area a).meas.pow_const 2
  have he := integral_map (μ := μ) hm.aemeasurable
    ((hf.comp (measurable_const (a := (↑(n+1:ℕ):ℝ)) |>.mul measurable_id)).aestronglyMeasurable)
  rw [uniform_square G a,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one] at he
  simp only [Function.comp_def,id_eq] at he
  rw [intervalIntegral.integral_comp_mul_left f (by positivity),mul_zero,mul_one] at he
  rw [volumeN,integral_smul_measure,ENNReal.toReal_natCast,← he,smul_eq_mul,
    smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

theorem number (B : Axes μ d R) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) :
    (∫ u in 0..↑(n+1:ℕ), profile B k q a n u) = ↑(n+1:ℕ) := by
  rw [← radial_integral B.area a (continuous B hk hq a n).measurable]
  simp_rw [profile_at B]
  exact count B.area hk hq a n

theorem moment_u (D : Regular B) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) :
    (∫ u in 0..↑(n+1:ℕ), u * profile B k q a n u) =
    ↑(n+1:ℕ) * (degree k q (n+1) / power k q (n+1)) := by
  have hm : Measurable (fun u ↦ u * profile B k q a n u) :=
    measurable_id.mul (continuous B hk hq a n).measurable
  rw [← radial_integral B.area a hm,← moment D hk hq a n,first,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [profile_at B]
  ring

end Laughlin.Guest
