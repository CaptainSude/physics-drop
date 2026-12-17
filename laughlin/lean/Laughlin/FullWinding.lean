import Laughlin.BraidCharacters

/-!
# A positive circuit around another hole has twice the exchange angle

The control holds the other pin outside the same circle. Common durations
are optional, since the initial energy is exactly zero on both paths.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Braid MeasureTheory Filter Real
open scoped Topology
variable {r b : ℝ} {T S : ℕ → ℝ}
  (hr : 0 < r) (hb : r < b)
  (ht : ∀ᶠ N in atTop, 0 < T N)
  (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))
  (hs : ∀ᶠ N in atTop, 0 < S N)
  (other : Tendsto (fun N : ℕ ↦ (N:ℝ)/S N) atTop (𝓝 0))
include hr hb ht clock hs other

theorem winding :
    Tendsto (fun N ↦ Lab.control r 0 T N / Lab.control r b S N) atTop
      (𝓝 (Complex.exp (((2*π/3:ℝ):ℂ)*Complex.I))) := by
  have he := compare (inside_track hr).closed ht clock (control_track hr hb).closed hs other
    (matched_area hr hb)
  rw [full hr,reference hr hb,sub_zero,Int.cast_ofNat] at he
  exact he

theorem separate_times :
    Tendsto (fun N ↦ Lab.exchange r T N / Lab.control r b S N) atTop
      (𝓝 (Complex.exp (((π/3:ℝ):ℂ)*Complex.I))) := by
  have hu : Braid.field (Braid.exchange r) = Braid.field (control r b) := by
    funext t
    rw [Braid.field,Braid.field,(exchange_track hr hb).speed_eq,
      (control_track hr hb).speed_eq,area_equal hr.le]
  have he := compare (exchange_track hr hb).closed ht clock (control_track hr hb).closed hs other
    (congrArg angle hu)
  rw [half hr hb,reference hr hb,sub_zero,Int.cast_one,one_mul] at he
  exact he

end Laughlin.Statistics
