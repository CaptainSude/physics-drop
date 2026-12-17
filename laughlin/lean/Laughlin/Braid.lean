import Laughlin.Connection
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two closed experiments

Two opposite semicircles exchange the two labels. The control moves a single
label around the full circle with the other fixed at a real point R > r. Both
the cancellation of area and the control's zero winding are checked here.
-/

noncomputable section
open MeasureTheory Complex Real
open scoped ComplexConjugate
namespace Laughlin.Braid
open Chart

def phase (θ : ℝ) := Complex.exp (θ * I)

@[simp] theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_pi : phase π = -1 := exp_pi_mul_I
@[simp] theorem phase_turn : phase (2*π) = 1 := by
  simp [phase, exp_two_pi_mul_I]

theorem phase_add (θ φ : ℝ) : phase (θ+φ) = phase θ * phase φ := by
  rw [phase, ofReal_add, add_mul, Complex.exp_add]; rfl

theorem phase_sub (θ φ : ℝ) : phase (θ-φ) = phase θ / phase φ := by
  rw [phase, ofReal_sub, sub_mul, Complex.exp_sub]; rfl

def circle (r ω t : ℝ) : ℂ := r * phase (ω*t)

def velocity (r ω t : ℝ) : ℂ := ω * I * circle r ω t

theorem circle_deriv (r ω t : ℝ) :
    HasDerivAt (circle r ω) (velocity r ω t) t := by
  have ht : HasDerivAt (fun u : ℝ ↦ ((ω*u : ℝ) : ℂ)) (ω:ℂ) t := by
    simpa using ((hasDerivAt_id' t).const_mul ω).ofReal_comp
  have h := ((ht.mul_const I).cexp).const_mul (r:ℂ)
  unfold velocity circle phase
  convert h using 1
  ring

theorem circle_norm {r : ℝ} (hr : 0 ≤ r) (ω t : ℝ) : ‖circle r ω t‖ = r := by
  rw [circle, norm_mul, Complex.norm_of_nonneg hr, phase_norm, mul_one]

def exchange (r t : ℝ) : Config 2 := ![circle r π t, -circle r π t]
def exchangeV (r t : ℝ) : Config 2 := ![velocity r π t, -velocity r π t]
def control (r R t : ℝ) : Config 2 := ![circle r (2*π) t, (R:ℂ)]
def controlV (r t : ℝ) : Config 2 := ![velocity r (2*π) t, 0]

theorem exchange_deriv (r t : ℝ) (i : Fin 2) :
    HasDerivAt (fun u ↦ exchange r u i) (exchangeV r t i) t := by
  fin_cases i
  · exact circle_deriv r π t
  · exact (circle_deriv r π t).neg

theorem control_deriv (r R t : ℝ) (i : Fin 2) :
    HasDerivAt (fun u ↦ control r R u i) (controlV r t i) t := by
  fin_cases i
  · exact circle_deriv r _ t
  · exact hasDerivAt_const t _

theorem endpoints (r R : ℝ) :
    exchange r 1 0 = exchange r 0 1 ∧ exchange r 1 1 = exchange r 0 0 ∧
    control r R 1 = control r R 0 := by
  simp [exchange, control, circle]

theorem circle_area {r : ℝ} (hr : 0 ≤ r) (ω t : ℝ) :
    Chart.eta (circle r ω t) (velocity r ω t) = ω*r^2 / (1+r^2) := by
  unfold Chart.eta velocity
  rw [mul_left_comm, conj_mul', normSq_eq_norm_sq, circle_norm hr]
  simp [Complex.mul_im, pow_two]

theorem area_equal {r : ℝ} (hr : 0 ≤ r) (R t : ℝ) :
    area (exchange r t) (exchangeV r t) =
    area (control r R t) (controlV r t) := by
  have hn : ∀ z v, Chart.eta (-z) (-v) = Chart.eta z v := by intros; simp [Chart.eta]
  have hz : Chart.eta R 0 = 0 := by simp [Chart.eta]
  simp only [area, exchange, exchangeV, control, controlV, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hn, hz, circle_area hr]
  ring

theorem exchange_winding {r : ℝ} (hr : 0 < r) (t : ℝ) :
    winding (exchange r t) (exchangeV r t) = π := by
  rw [winding_two]
  let z := circle r π t
  have hn : z ≠ 0 := norm_pos_iff.mp (by rw [show ‖z‖ = r from circle_norm hr.le π t]; exact hr)
  change (((π:ℂ) * I * z - -((π:ℂ) * I * z)) / (z - -z)).im = π
  have he : ((π:ℂ)*I*z - -((π:ℂ)*I*z))/(z - -z) = (π:ℂ)*I := by
    rw [sub_neg_eq_add, sub_neg_eq_add, ← two_mul, ← two_mul]
    field_simp
  rw [he]; simp

variable {r R : ℝ}

theorem outside (hr : 0 ≤ r) (hR : r < R) (t : ℝ) :
    (R:ℂ) - circle r (2*π) t ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  rw [sub_re, ofReal_re]
  have h := Complex.re_le_norm (circle r (2*π) t)
  rw [circle_norm hr] at h
  linarith

theorem control_angle (hr : 0 ≤ r) (hR : r < R) (t : ℝ) :
    HasDerivAt (fun u ↦ (Complex.log ((R:ℂ)-circle r (2*π) u)).im)
      (winding (control r R t) (controlV r t)) t := by
  have h := ((circle_deriv r (2*π) t).const_sub (R:ℂ)).clog_real (outside hr hR t)
  have he := imCLM.hasFDerivAt.comp_hasDerivAt t h
  rw [winding_two]
  simp only [control, controlV, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  rw [← neg_sub (R:ℂ), div_neg, ← neg_div]
  exact he

theorem control_cont (hr : 0 ≤ r) (hR : r < R) :
    Continuous (fun t ↦ winding (control r R t) (controlV r t)) := by
  simp only [winding_two, control, controlV, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  have hc : Continuous (circle r (2*π)) := continuous_iff_continuousAt.mpr
    (fun t ↦ (circle_deriv r (2*π) t).continuousAt)
  have hn : ∀ t, circle r (2*π) t - (R:ℂ) ≠ 0 := fun t ↦ by
    rw [← neg_sub (R:ℂ)]
    exact neg_ne_zero.mpr (slitPlane_ne_zero (outside hr hR t))
  exact continuous_im.comp ((continuous_const.mul hc).div (hc.sub continuous_const) hn)

theorem control_winding (hr : 0 ≤ r) (hR : r < R) :
    (∫ t in (0:ℝ)..1, winding (control r R t) (controlV r t)) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ control_angle hr hR t) ((control_cont hr hR).intervalIntegrable _ _)]
  simp [circle]

end Laughlin.Braid
