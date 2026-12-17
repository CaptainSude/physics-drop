import Laughlin.PluralDeterminant

/-! # Degree exhaustion in homogeneous coordinates -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart
variable {p : Config m} {w : Space (q+1)}
variable {y : Fin n → Pair} {C : Turn}

theorem cross_scale (a b : ℂ) (r s : Pair) :
    cross (a • r) (b • s) = a * b * cross r s := by
  simp only [cross,Pi.smul_apply,smul_eq_mul]
  ring

theorem scaled_wave (z : Config n) (r : Fin n → Pair) (A : Fin m → Pair) :
    exteriorWave A (fun i ↦ z i • r i) =
      (∏ i, z i ^ flux n m) * exteriorWave A r := by
  have hp (i j) :
      (if i < j then cross (z i • r i) (z j • r j) ^ 3 else 1) =
      (if i < j then z i ^ 3 * z j ^ 3 else 1) *
      (if i < j then cross (r i) (r j) ^ 3 else 1) := by
    split <;> simp [cross_scale,mul_pow]
  have hf (i) : factors A (z i • r i) = z i ^ m * factors A (r i) := by
    have he (j) : cross (A j) (z i • r i) = z i * cross (A j) (r i) :=
      by simpa using cross_scale 1 (z i) (A j) (r i)
    simp [factors,he,prod_mul_distrib]
  rw [exteriorWave,exteriorWave]
  simp_rw [hp,hf,prod_mul_distrib]
  rw [degrees (fun i ↦ z i ^ 3)]
  simp_rw [flux,pow_add,pow_mul,prod_mul_distrib]
  ring

end Laughlin.Occupied.Cut
