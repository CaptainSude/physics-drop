import Laughlin.WindingPairs

/-!
# The total change of pair arguments is an integer multiple of π

Using ordered differences gives the discriminant up to a fixed sign.
It closes even when the path permutes the marked points.
-/
noncomputable section
namespace Laughlin.Braid
open Chart Filter MeasureTheory Finset Set Real
open scoped Topology ComplexConjugate
variable {m n N : ℕ} {z w : ℝ → Config m} {t r : ℝ}
open Discriminant

theorem Loop.integral (P : Loop z) : ∃ k : ℤ, angle (turn z) = k*π := by
  obtain ⟨e,he⟩ := P.closed
  have hc : value (z 1) = value (z 0) := by rw [he,permute]
  obtain ⟨k,hk⟩ := period (f := value ∘ z) (Discriminant.smooth P) (nonzero P 0) hc (differential P)
  refine ⟨k,?_⟩
  simp_rw [imaginary] at hk
  rw [intervalIntegral.integral_const_mul] at hk
  unfold angle
  linarith only [hk]

theorem Closed.index (P : Closed z) : ∃! k : ℤ, angle (turn z) = k*π := by
  obtain ⟨w,Q,he⟩ := P.extend
  rw [← (show Agree w z from he).statistics]
  obtain ⟨k,hk⟩ := Q.integral
  exact ⟨k,hk,fun j hj ↦ Int.cast_injective (α := ℝ)
    (mul_right_cancel₀ Real.pi_ne_zero (hj.symm.trans hk))⟩

def exponent (P : Closed z) := P.index.exists.choose

theorem exponent_eq (P : Closed z) : angle (turn z) = exponent P * π := P.index.exists.choose_spec

end Laughlin.Braid
