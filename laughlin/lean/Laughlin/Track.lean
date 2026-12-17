import Laughlin.OrbitRates

/-! # The two actual circular paths and their common separation -/
noncomputable section
namespace Laughlin.Braid
open Real Chart Spin Tracer MeasureTheory

def clearance (r R : ℝ) := min (2*r) (R-r) / (1+R^2)

structure Track (r R : ℝ) (z v : ℝ → Config 2) : Prop where
  radius : 0 < r
  outside : r < R
  circular : TensorFields.Circular z
  derivative : ∀ t, Chart.velocity z (v t) t
  speed : ∀ t i, 3*‖v t i‖ ≤ 24*r
  bound : ∀ t i, ‖z t i‖ ≤ R
  apart : ∀ t, min (2*r) (R-r) ≤ ‖z t 0-z t 1‖
  closes : ∃ e : Equiv.Perm (Fin 2), z 1 = z 0 ∘ e

variable {r R : ℝ} {z v : ℝ → Config 2}

theorem clearance_pos (hr : 0 < r) (hR : r < R) : 0 < clearance r R :=
  div_pos (lt_min (by positivity) (sub_pos.mpr hR)) (by positivity)

theorem speed_circle (hr : 0 < r) {ω : ℝ} (hw : |ω| ≤ 8) (t : ℝ) :
    3*‖Braid.velocity r ω t‖ ≤ 24*r := by
  rw [Braid.velocity,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    mul_one,circle_norm hr.le]
  linarith only [mul_le_mul_of_nonneg_right hw hr.le]

theorem exchange_track (hr : 0 < r) (hR : r < R) :
    Track r R (exchange r) (exchangeV r) := by
  have hω : |π| ≤ 8 := by rw [abs_of_pos pi_pos]; linarith only [pi_le_four]
  refine ⟨hr,hR,?_,exchange_deriv r,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨r,π,hω,fun _ ↦ rfl⟩
    exact ⟨-(r:ℂ),π,hω,fun u ↦ by simp [exchange,circle,orbit]⟩
  · intro t i
    fin_cases i <;> simpa [exchangeV] using speed_circle hr hω t
  · intro t i
    fin_cases i <;> simp [exchange,circle_norm hr.le,hR.le]
  · intro t
    change _ ≤ ‖circle r π t - -circle r π t‖
    rw [sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_ofNat,circle_norm hr.le]
    exact min_le_left _ _
  refine ⟨Equiv.swap 0 1,?_⟩
  funext i
  fin_cases i <;> simp [exchange,circle]

theorem control_track (hr : 0 < r) (hR : r < R) :
    Track r R (control r R) (controlV r) := by
  have hω : |2*π| ≤ 8 := by rw [abs_of_pos (by positivity)]; linarith only [pi_le_four]
  have hn := hr.trans hR
  refine ⟨hr,hR,?_,control_deriv r R,?_,?_,?_,Equiv.refl _,(endpoints r R).2.2⟩
  · intro i
    fin_cases i
    · exact ⟨r,2*π,hω,fun _ ↦ rfl⟩
    exact ⟨R,0,by norm_num,fun u ↦ by simp [control,orbit]⟩
  · intro t i
    fin_cases i
    · exact speed_circle hr hω t
    simp [controlV]; positivity
  · intro t i
    fin_cases i <;> simp [control,circle_norm hr.le,hR.le,abs_of_pos hn]
  intro t
  change _ ≤ ‖circle r (2*π) t - (R:ℂ)‖
  rw [norm_sub_rev]
  refine (min_le_right _ _).trans ?_
  simpa only [Complex.norm_of_nonneg hn.le,circle_norm hr.le] using
    norm_sub_norm_le (R:ℂ) (circle r (2*π) t)

end Laughlin.Braid
