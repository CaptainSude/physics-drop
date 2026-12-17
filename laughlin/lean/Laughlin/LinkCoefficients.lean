import Laughlin.LinkMatrices

/-!
# Two normalizations of the pair coefficient

At total degree p+1 our index is p+1 and the external index is p.
The order of the difference is reversed. Only the sign of the row changes.
-/
noncomputable section
namespace Laughlin.Occupied.Link
open Finset Real
open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder
variable {q p : ℕ}
local notation "FMat" => OAI.LaughlinFock.FockMatrix
local notation "Orb" => OAI.LaughlinFock.Orbital

open Deletion
open OAI.LaughlinFock (pairCoefficient pairCoefficient_eq)

theorem fraction (hp : p < 2*q-1) (i j : ℕ) :
    (q.descFactorial i : ℝ) * q.descFactorial j * p.factorial /
      ((q:ℝ) * (2*q-2).descFactorial p * i.factorial * j.factorial) =
    (bin q i * bin q j) / flux q (p+1) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 0 < (p.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₂ : 0 < (i.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₃ : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₄ : 0 < ((2*q-2).choose p:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,flux,bin,
    Nat.add_sub_cancel]
  field_simp

theorem coefficient (hp : p < 2*q-1) (i j : Orb q) (h : i.val + j.val = p+1) :
    pairCoefficient q p i j = -cg q (p+1) i.val := by
  rw [pairCoefficient_eq,if_pos h,fraction hp, cg, Deletion.mass,
    show p+1-i.val = j.val by omega,jump,← h,Nat.cast_add]
  ring

end Laughlin.Occupied.Link
