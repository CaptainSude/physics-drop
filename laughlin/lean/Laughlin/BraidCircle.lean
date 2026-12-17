import Laughlin.BraidIndex

/-! # Full winding around a second quasihole and a reference run -/
noncomputable section
namespace Laughlin.Braid
open Chart Real Complex
variable {r b : ℝ} {z v : ℝ → Config 2}

theorem Track.closed (G : Track r b z v) : Closed z :=
  ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ circle_smooth G.circular i).contDiffAt,
    fun t _ ↦ G.distinct t,G.closes⟩

theorem Track.speed_eq (G : Track r b z v) : Braid.speed z = v :=
  funext fun t ↦ funext fun i ↦ (G.derivative t i).deriv

theorem inside_track (hr : 0 < r) : Track r (2*r) (control r 0) (controlV r) := by
  have hb : r < 2*r := by linarith
  have hω : |2*π| ≤ 8 := by rw [abs_of_pos (by positivity)]; linarith only [pi_le_four]
  refine ⟨hr,hb,?_,control_deriv r 0,?_,?_,?_,Equiv.refl _,(endpoints r 0).2.2⟩
  · intro i
    fin_cases i
    · exact ⟨r,2*π,hω,fun _ ↦ rfl⟩
    exact ⟨0,0,by norm_num,fun u ↦ by simp [control,Spin.orbit]⟩
  · intro t i
    fin_cases i
    · exact speed_circle hr hω t
    simp [controlV]; positivity
  · intro t i
    fin_cases i <;> simp [control,circle_norm hr.le,hb.le]; positivity
  intro t
  change min _ _ ≤ ‖circle r (2*π) t - (↑(0:ℝ):ℂ)‖
  rw [ofReal_zero,sub_zero,circle_norm hr.le]
  exact (min_le_right ..).trans (by linarith)

theorem inside_turn (hr : 0 < r) : turn (control r 0) = fun _ ↦ 2*π := by
  funext t
  rw [turn,(inside_track hr).speed_eq,winding_two]
  simp only [control,controlV,Matrix.cons_val_zero,Matrix.cons_val_one,sub_zero,ofReal_zero]
  have hn : circle r (2*π) t ≠ 0 := norm_pos_iff.mp (by rw [circle_norm hr.le]; exact hr)
  rw [Braid.velocity,mul_div_cancel_right₀ _ hn]
  simp

end Laughlin.Braid
