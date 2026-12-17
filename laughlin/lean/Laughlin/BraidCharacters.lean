import Laughlin.BraidCircle

/-! # The integer exponents of the reference, exchange and winding experiments -/
noncomputable section
namespace Laughlin.Braid
open Chart Real Complex
variable {r b : ℝ} {z v : ℝ → Config 2}

theorem index_eq (P : Closed z) {k : ℤ} (h : angle (turn z) = k * π) :
    exponent P = k := P.index.unique (exponent_eq P) h

theorem reference (hr : 0 < r) (hb : r < b) :
    exponent (control_track hr hb).closed = 0 := by
  apply index_eq
  simp only [turn,(control_track hr hb).speed_eq,angle,control_winding hr.le hb,Int.cast_zero,zero_mul]

theorem half (hr : 0 < r) (hb : r < b) :
    exponent (exchange_track hr hb).closed = 1 := by
  apply index_eq
  simp [turn,(exchange_track hr hb).speed_eq,angle,exchange_winding hr]

theorem full (hr : 0 < r) : exponent (inside_track hr).closed = 2 := by
  apply index_eq
  simp [inside_turn hr,angle]

theorem matched_area (hr : 0 < r) (hb : r < b) :
    angle (field (control r 0)) = angle (field (control r b)) := by
  have he : field (control r 0) = field (control r b) := by
    funext t
    rw [field,field,(inside_track hr).speed_eq,(control_track hr hb).speed_eq,
      ← area_equal hr.le,← area_equal hr.le]
  rw [he]

end Laughlin.Braid
