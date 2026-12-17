import Laughlin.SpinWeights

/-! # Exact identification of both families of finite polynomials -/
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

def planeNorm (n : ℕ) (p : Config 2) :=
  ∫ y : Config n, ‖wave p y‖^2 ∂configMeasure plane n

theorem plane_initial (n) : planeNorm n 0 = denominator n flat :=
  (table 2 n).plane

theorem plane_eval (n) (w : ℂ) :
    planeNorm n (pair w) = ∑ k ∈ range (n+1), ‖w^2‖^(2*k)*score n k flat := by
  have h := (plane_rule (flux n 2) n).integral le_rfl (w^2)
  have he (x : Config n) : wave (pair w) x = assembled power (w^2) x := by
    simp_rw [pair,physical,split_sum,assembled,← (column n _).value]
  rw [one_mul] at h
  simp_rw [planeNorm,he]
  exact h

theorem radial_quotient (hw : ‖w‖^2 = s*t) (n : ℕ) (wgt : ℕ → ℝ) :
    (∑ k ∈ range (n+1), ‖w^2‖^(2*k)*score n k wgt) / denominator n wgt =
      radial n (fun k ↦ coeff n k wgt t) s := by
  rw [sum_div,radial]
  apply sum_congr rfl
  intro k _
  rw [coeff,norm_pow,hw,mul_pow]
  ring

theorem gaussian_ratio (hw : ‖w‖^2 = s*(3/4)) (n) :
    planeNorm n (pair w) / planeNorm n 0 = curves gaussian n s := by
  rw [plane_eval,plane_initial]
  exact radial_quotient hw _ _

theorem round_ratio [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (O : Pointed B C) (hw : ‖w‖^2 = s*length n) :
    spinNorm C n (pair w) / spinNorm C n 0 = curves round n s := by
  obtain ⟨a,(O : AtPole B C a)⟩ := O
  rw [O.evaluate,O.initial,mul_div_mul_left _ _ (scalar_pos ..).ne']
  exact radial_quotient hw _ _

end Laughlin.Split
