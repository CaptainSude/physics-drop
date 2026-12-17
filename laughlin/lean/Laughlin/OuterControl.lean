import Laughlin.SpinExchange
import Laughlin.TrackBounds

/-! # A fixed exterior pin removes precisely the smooth part of the angle -/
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

theorem distant (G : SphereArea μ d) (C : Affine μ d)
    (hr : 0 < r) (hb : 2*r ≤ b) (hu : b ≤ 1) (t) :
    Apart d (b/4) (C.point ∘ control r b t) := by
  have h := control_track hr (show r < b by linarith)
  let z := control r b t
  have hs : b-r ≤ ‖z 0 - z 1‖ := by
    change b-r ≤ ‖circle r (2*π) t - (b:ℂ)‖
    rw [norm_sub_rev]
    simpa only [Complex.norm_of_nonneg (by linarith : 0 ≤ b),circle_norm hr.le]
      using norm_sub_norm_le (b:ℂ) (circle r (2*π) t)
  have he : ‖z 0-z 1‖ ≤ d (C.point (z 0)) (C.point (z 1))*(1+b^2) := by
    apply le_of_sq_le_sq _ (mul_nonneg ((G.area _).nn _) (by positivity))
    rw [norm_sub_rev,Complex.sq_norm,C.distance,mul_pow,sq (1+b^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (h.bounded t 0) (h.bounded t 1) (Chart.metric_pos _).le (by positivity))
      (sq_nonneg _)
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (show 1+b^2 ≤ 2 by nlinarith) ((G.area _).nn _))
  rw [show C.point ∘ Braid.control r b t = ![C.point (z 0),C.point (z 1)] by funext i; fin_cases i <;> rfl]
  apply two_apart G (x := C.point (z 1)) (a := C.point (z 0))
  linarith only [hs,he',hb]

theorem control_sum (hr : 0 ≤ r) (t) :
    ∑ i, ‖controlV r t i‖ = 2*π*r := by
  simp only [Fin.sum_univ_two,controlV,Matrix.cons_val_zero,Matrix.cons_val_one,norm_zero,
    add_zero,Braid.velocity,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (by positivity : 0 ≤ 2*π),Complex.norm_I,mul_one,circle_norm hr]

theorem control_model (n : ℕ) (hr : 0 ≤ r) (b t) :
    modelConnection n (control r b t) (controlV r t) =
      -π*smoothTerm n r + winding (control r b t) (controlV r t)/3 := by
  have hz : Chart.eta b 0 = 0 := by simp [Chart.eta]
  simp only [modelConnection,Chart.area,Braid.control,controlV,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,hz,circle_area hr,add_zero,smoothTerm,Nat.cast_ofNat]
  ring

theorem control_int (n : ℕ) (hr : 0 ≤ r) (hb : r < b) :
    (∫ t in (0:ℝ)..1, modelConnection n (control r b t) (controlV r t)) =
      -π*smoothTerm n r := by
  simp_rw [control_model n hr]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((control_cont hr hb).intervalIntegrable .. |>.div_const (3:ℝ)),
    intervalIntegral.integral_const,intervalIntegral.integral_div,control_winding hr hb]
  simp

end Laughlin.Split
