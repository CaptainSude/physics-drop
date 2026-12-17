import Laughlin.TiltComparison

/-! # A finite precision scale for the planar estimates

Each loss of one unit absorbs the prescribed bound on the size of the
system. The initial precision and this bound grow at different rates.
-/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

structure Precision where
  B : ℝ
  high : 8 ≤ B

variable {i j k : ℕ}
namespace Precision
variable (P : Precision)

theorem one : 1 ≤ P.B := by linarith only [P.high]
theorem pos : 0 < P.B := zero_lt_one.trans_le P.one

def e (k : ℕ) := (P.B^k)⁻¹

theorem positive (k : ℕ) : 0 < P.e k := inv_pos.mpr (pow_pos P.pos _)
theorem small (k : ℕ) : P.e k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ P.one)

theorem weaker (h : i ≤ j) : P.e j ≤ P.e i :=
  by simpa only [one_div] using one_div_le_one_div_of_le (pow_pos P.pos i) (pow_le_pow_right₀ P.one h)

@[simp] theorem zero : P.e 0 = 1 := by simp [e]
theorem add (i j : ℕ) : P.e (i+j) = P.e i * P.e j := by rw [e,e,e,pow_add,mul_inv]

theorem cancel (i j : ℕ) : P.B^i * P.e (i+j) = P.e j := by
  rw [P.add,show P.e i = (P.B^i)⁻¹ from rfl,mul_inv_cancel_left₀ (pow_pos P.pos _).ne']

theorem pay (k : ℕ) : P.B * P.e (k+1) = P.e k := by
  rw [Nat.add_comm,← P.cancel 1 k,pow_one]

theorem two (k : ℕ) : P.e (k+1) + P.e (k+1) ≤ P.e k := by
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ P.B by linarith only [P.high])
    (P.positive (k+1)).le).trans_eq (P.pay k)

end Precision
end Laughlin.Plane

