import Laughlin.RowKernel

/-! # The index and normalization conventions of the unpinned gap theorem -/
noncomputable section
namespace Laughlin.Occupied.Source
open Finset Real
open scoped RealInnerProductSpace
variable {n q i b : ℕ}
open Deletion

/-- The normalization in (2.5) of Uniform stability of the spherical Laughlin gap. -/
def divisor (q b : ℕ) :=
  (b:ℝ) * (2*q-b) / (2*(2*q-1)) * bin (2*q) b

theorem divisor_eq (hb : b ∈ Ico 1 (2*q)) : divisor q b = flux q b := by
  rw [mem_Ico] at hb
  have hd := Deletion.down (q := 2*q) (i := b) (by omega) hb.1
  have hs := stay (q := 2*q-1) (by omega) (b-1)
  rw [Nat.cast_sub (by omega : 1 ≤ 2*q),Nat.cast_sub hb.1,show 2*q-1-1 = 2*q-2 by omega] at hs
  push_cast at hd hs
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  rw [divisor,div_mul_eq_mul_div,div_eq_iff (by linarith : 2*(2*(q:ℝ)-1) ≠ 0),flux]
  linear_combination (2*(q:ℝ)-b)*hd + 2*(q:ℝ)*hs

def weight (q b i : ℕ) :=
  (√(divisor q b))⁻¹ * (↑(b-i:ℕ)-(i:ℝ)) * √(bin q i) * √(bin q (b-i))

theorem weight_eq (hb : b ∈ Ico 1 (2*q)) (hi : i ∈ slots q b) :
    weight q b i = cg q b i := by
  have hii := (mem_slots.mp hi).1
  rw [weight,divisor_eq hb,Nat.cast_sub (by omega : i ≤ b),cg,
    sqrt_div (mass_nn q b i),Deletion.mass,sqrt_mul (bin_nn ..),jump]
  ring

def B (q b : ℕ) : End (q+1) :=
  ∑ i ∈ slots q b, weight q b i • (cut _ (b-i) * cut _ i)

theorem B_eq (hb : b ∈ Ico 1 (2*q)) : B q b = row q b := by
  exact sum_congr rfl fun i hi ↦ by rw [weight_eq hb hi]

end Laughlin.Occupied.Source
