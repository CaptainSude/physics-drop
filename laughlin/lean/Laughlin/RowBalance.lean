import Laughlin.Release
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Detailed balance in a spin row

For the one-pin estimate we delete orbital zero instead of the top
orbital. The reflection exchanges these two conventions. A row is
indexed by the sum b of its two orbital numbers.
-/
noncomputable section
namespace Laughlin.Deletion
open Real Finset
variable {q b i j k : ℕ} {B : ℝ}

def bin (q i : ℕ) : ℝ := q.choose i
def mass (q b i : ℕ) := bin q i * bin q (b-i)
def jump (b i : ℕ) : ℝ := b-2*(i:ℝ)
def right (q b i : ℕ) := ((q:ℝ)-i)*((b:ℝ)-i)
def left (q b i : ℕ) := (i:ℝ)*((q:ℝ)-((b:ℝ)-i))
def flux (q b : ℕ) := (q:ℝ)*bin (2*q-2) (b-1)

theorem bin_nn (q i) : 0 ≤ bin q i := Nat.cast_nonneg _
theorem mass_nn (q b i) : 0 ≤ mass q b i := mul_nonneg (bin_nn ..) (bin_nn ..)

theorem down (hq : 1 ≤ q) (hi : 1 ≤ i) :
    bin q i * i = (q:ℝ)*bin (q-1) (i-1) := by
  unfold bin
  exact_mod_cast (by simpa [Nat.sub_add_cancel hq,Nat.sub_add_cancel hi] using
    (Nat.succ_mul_choose_eq (q-1) (i-1)).symm :
      q.choose i * i = q * (q-1).choose (i-1))

theorem stay (hq : 1 ≤ q) (i : ℕ) :
    bin q i * ((q:ℝ)-i) = (q:ℝ)*bin (q-1) i := by
  have h : (q-1).choose i * q = q.choose i * (q-i) := by
    simpa only [Nat.sub_add_cancel hq] using Nat.choose_mul_succ_eq (q-1) i
  rcases le_or_gt i q with hi|hi
  · unfold bin
    rw [← Nat.cast_sub hi]
    exact_mod_cast h.symm.trans (Nat.mul_comm ..)
  simp [bin,Nat.choose_eq_zero_of_lt hi,Nat.choose_eq_zero_of_lt (by omega : q-1 < i)]

theorem conductance (hq : 1 ≤ q) (hi : i < b) :
    mass q b i * right q b i = (q:ℝ)^2 * mass (q-1) (b-1) i := by
  unfold mass right
  rw [← Nat.cast_sub hi.le,mul_mul_mul_comm,stay hq,down hq (by omega),
    show b-i-1=b-1-i by omega]
  ring

theorem balance (hq : 1 ≤ q) (hi : i < b) :
    mass q b (i+1) * left q b (i+1) = mass q b i * right q b i := by
  rw [conductance hq hi]
  unfold mass left
  rw [← Nat.cast_sub hi,mul_mul_mul_comm,down hq (by omega),stay hq,
    show b-(i+1)=b-1-i by omega,Nat.add_sub_cancel]
  ring

theorem vanish (q b) : mass q b b * right q b b = 0 := by simp [right]

theorem transfer (hq : 1 ≤ q) (b) (f : ℝ → ℝ) :
    ∑ i ∈ range (b+1), mass q b i * left q b i * f (jump b i) =
    ∑ i ∈ range (b+1), mass q b i * right q b i * f (jump b i-2) := by
  rw [sum_range_succ',sum_range_succ (fun i ↦ mass q b i * right q b i * f (jump b i-2)),
    vanish,zero_mul,show left q b 0 = 0 by simp [left],mul_zero,zero_mul]
  congr 1
  exact sum_congr rfl fun i hi ↦ by
    rw [balance hq (mem_range.mp hi),show jump b (i+1) = jump b i-2 by unfold jump; push_cast; ring]

theorem integration (hq : 1 ≤ q) (b) (f : ℝ → ℝ) :
    (q:ℝ) * (∑ i ∈ range (b+1), mass q b i * (jump b i * f (jump b i))) =
    ∑ i ∈ range (b+1), mass q b i * right q b i * (f (jump b i)-f (jump b i-2)) := by
  simp_rw [mul_sub (mass q b _ * right q b _)]
  rw [sum_sub_distrib,← transfer hq,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ ↦ by unfold jump left right; ring

end Laughlin.Deletion
