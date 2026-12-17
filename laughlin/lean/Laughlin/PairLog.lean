import Laughlin.PairLatitude

/-! # Exact logarithmic identity with the unpinned and one-pin constants removed -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
open Tracer Tracer.Plasma
open Transport
variable {γ : ℝ → X}

theorem area_cancel (hn : 1 ≤ n) (t : ℝ) : ‖(t:ℂ)‖^2 = area n t * length n := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,area,length,mul_right_comm,
    mul_inv_cancel₀ (by positivity),one_mul]

theorem area_derivative (n t) : HasDerivAt (area n) (8*n*t) t := by
  apply (power_derivative 2 (4*n) t).congr_deriv
  norm_num; ring_nf; simp

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem spin_pos (G : SphereArea μ d) (C : Affine μ d) (n p) :
    0 < spinNorm C n p :=
  mul_pos (metricProd_pos ..) (Z_pos G ..)

theorem round_pos (O : Pointed B C) (hn : 1 ≤ n) (t) :
    0 < curves round n (area n t) := by
  rw [← round_ratio O (area_cancel hn t)]
  exact div_pos (spin_pos B.area ..) (spin_pos B.area ..)

theorem single_offset (B : Axes μ d R) (n : ℕ) (a x) :
    log (Z μ d n ![a,x]) = interaction μ d n a x - offset μ d n a := by
  rw [interaction,offset,Z_single B n 1 a x,log_div
    (mul_ne_zero (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne')
    (mul_ne_zero (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne'),
    log_mul (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne',
    log_mul (Z_pos B.area _ _).ne' (Z_pos B.area _ _).ne']
  ring

theorem radial_metric (n : ℕ) (t : ℝ) :
    log (metricProd (pair t) n) = 2*n*log (1+t^2) := by
  simp [metricProd,Fin.prod_univ_two,pair,metric,← sq]
  ring

theorem log_ratio (h : Meridian B a γ) (O : Pointed B C) (hn : 1 ≤ n) (t : ℝ) :
    log (curves round n (area n t)) =
    2*n*log (1+t^2) + interaction μ d n a (γ (polarAngle t))
      - (offset μ d n a + log (spinNorm C n 0)) := by
  rw [← round_ratio O (area_cancel hn t),log_div (spin_pos B.area ..).ne' (spin_pos B.area ..).ne',
    spinNorm,log_mul (metricProd_pos _ _).ne' (Z_pos B.area _ _).ne',radial_metric,
    pair_meridian h C,single_offset B]
  ring

end Laughlin.Split
