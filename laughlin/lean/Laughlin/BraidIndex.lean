import Laughlin.WindingClass

/-!
# The exchange character on closed paths

After removing the geometric contribution, a path with exponent k has
limiting amplitude exp(iπk/3). For two loops with identical geometric
integrals this correction cancels exactly in a quotient.
-/
noncomputable section
namespace Laughlin.Statistics
open Occupied Braid MeasureTheory Filter Real
open scoped Topology
variable {m : ℕ} [NeZero m]
  {z w : ℝ → Chart.Config m} (P : Closed z)
  {T S : ℕ → ℝ}
  (ht : ∀ᶠ N in atTop, 0 < T N)
  (clock : Tendsto (fun N : ℕ ↦ (N:ℝ)/T N) atTop (𝓝 0))
include P ht clock

theorem index :
    Tendsto (compensated z T) atTop (𝓝 (phase ((Braid.exponent P:ℝ)*π/3))) := by
  rw [← exponent_eq]
  exact holonomy P ht clock

theorem modulus :
    Tendsto (fun N ↦ ‖Lab.result N z (T N)‖) atTop (𝓝 1) := by
  simpa only [compensated,norm_mul,phase_norm,mul_one] using (index P ht clock).norm

theorem compare (Q : Closed w) (hs : ∀ᶠ N in atTop, 0 < S N)
    (other : Tendsto (fun N : ℕ ↦ (N:ℝ)/S N) atTop (𝓝 0))
    (matched : angle (field z) = angle (field w)) :
    Tendsto (fun N ↦ Lab.result N z (T N) / Lab.result N w (S N)) atTop
      (𝓝 (phase ((Braid.exponent P - Braid.exponent Q:ℤ)*π/3))) := by
  have hn (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _
  have ha := (index P ht clock).div (index Q hs other) (hn _)
  rw [← phase_sub,show (Braid.exponent P:ℝ)*π/3 - (Braid.exponent Q:ℝ)*π/3 =
    ((Braid.exponent P - Braid.exponent Q:ℤ):ℝ)*π/3 by push_cast; ring] at ha
  refine ha.congr (fun N ↦ ?_)
  change compensated z T N / compensated w S N = _
  rw [compensated,compensated,matched,mul_div_mul_right _ _ (hn _)]

end Laughlin.Statistics
