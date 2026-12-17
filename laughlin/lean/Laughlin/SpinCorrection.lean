import Laughlin.PairLog

/-! # The curvature term and the cotangent law at magnetic separation -/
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

def smoothTerm (n : ℕ) (t : ℝ) := 2*(n+1/3:ℝ)*t^2/(1+t^2)

theorem volume_derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ 2*n*log (1+t^2)) (4*n*t/(1+t^2)) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_add 1).log (by simp only [Pi.pow_apply]; positivity) |>.const_mul
    (2*n:ℝ)).congr_deriv
  simp only [Pi.pow_apply]; push_cast; ring

theorem adjust (ht : 0 < t) {n : ℕ} (e) :
    t/2 * (4*n*t/(1+t^2) + (-(cot (polarAngle t/2))/3 + e)*(4/(1+t^2))) =
      smoothTerm n t - 1/3 + separation t * e := by
  rw [cotangent,separation,smoothTerm]
  field_simp
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {r E : ℝ}

theorem corrected (h : Meridian B a γ) (O : Pointed B C) (hn : 1 ≤ n) (ht : 0 < t)
    (H : Observed B n ![a,γ (polarAngle t)] r E) :
    |smoothTerm n t - correction (curves round n) (area n t) - 1/3| ≤
      separation t * (√n*E) := by
  have hp : 0 < separation t := by unfold separation; positivity
  obtain ⟨e,he,h'⟩ := h.estimate (θ := polarAngle t) (by rw [latitude]; exact hp) H
  have hd := (((volume_derivative n t).add (h'.comp t (polar_derivative t))).sub_const
    (offset μ d n a + log (spinNorm C n 0)))
  have hg : HasDerivAt (fun s ↦ log (curves round n (area n s)))
      (deriv (curves round n) (area n t)*(8*n*t)/curves round n (area n t)) t :=
    (((radial_analytic n (round n) _).differentiableAt.hasDerivAt.comp t
      (area_derivative n t)).log (round_pos O hn t).ne')
  simp_rw [log_ratio h O hn] at hg
  have hu := congrArg (t/2 * ·) (hg.unique hd)
  dsimp only at hu
  rw [adjust ht] at hu
  have hw : correction (curves round n) (area n t) =
      smoothTerm n t - 1/3 + separation t * e := by
    rw [← hu,correction,euler]
    unfold area; ring
  rw [hw,show smoothTerm n t - (smoothTerm n t - 1/3 + separation t * e) - 1/3 =
    -(separation t*e) by ring,abs_neg,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left he hp.le

end Laughlin.Split
