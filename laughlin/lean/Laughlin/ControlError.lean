import Laughlin.OuterControl

/-! # Integrating the error for the distant stationary pin -/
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
open Chart.Group
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E} {S : Section V J n 2}
  {f : ℝ → ℝ}
variable {r b : ℝ} {p v : ℝ → Config 2}
open Braid Transport
variable {ε δ : ℝ} [FiniteDimensional ℝ E]

theorem control_estimate [IsProbabilityMeasure μ]
    (O : Pointed B C) (D : Chart.Isometry C S)
    (sk : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) (hr : 0 < r) (hb : r < b)
    (ht : ∀ t, Observed B n (C.point ∘ Braid.control r b t) δ ε) :
    |rotation S (Braid.control r b) / π + smoothTerm n r| ≤ 3*r*(√n*ε) := by
  have hv := control_track hr hb
  let M := fun t ↦ modelConnection n (Braid.control r b t) (controlV r t)
  have hm : Continuous M := by
    unfold M
    simp_rw [control_model n hr.le]
    exact continuous_const.add ((control_cont hr.le hb).div_const _)
  have he t : |rate S (Braid.control r b) t - M t| ≤ 3*r*(√n*ε)*π := by
    rw [rate_eq S sk (hv.derivative t)]
    apply (S.connection_estimate D sk O (ht t) (hv.distinct t) _).trans_eq
    rw [control_sum hr.le]
    ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t ↦ rate S (Braid.control r b) t - M t) (C := 3*r*(√n*ε)*π)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact he t)
  rw [intervalIntegral.integral_sub ((rate_continuous S hv).intervalIntegrable ..)
    (hm.intervalIntegrable ..),Real.norm_eq_abs,show (∫ t in (0:ℝ)..1, M t) = _
      from control_int n hr.le hb,sub_zero,abs_one,mul_one] at hi
  rw [← div_le_iff₀ pi_pos,← abs_of_pos pi_pos,← abs_div,abs_of_pos pi_pos] at hi
  apply le_trans _ hi
  apply le_of_eq
  congr 1
  unfold rotation
  have := pi_pos
  field_simp
  ring

theorem radius_zero (s : ℝ) : Tendsto (fun n ↦ radius n s) atTop (𝓝 0) := by
  simpa only [mul_zero,sqrt_zero] using (length_zero.const_mul s).sqrt

theorem magnetic_speed (hn : 1 ≤ n) (hs : 0 ≤ s) :
    radius n s * √n = √s/2 := by
  apply (sq_eq_sq₀ (by unfold radius; positivity) (by positivity)).mp
  rw [mul_pow,div_pow,radius_sq n hs,sq_sqrt hs,sq_sqrt (Nat.cast_nonneg _),length]
  field_simp
  ring

end Laughlin.Split
