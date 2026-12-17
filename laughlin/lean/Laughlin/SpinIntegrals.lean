import Laughlin.ContactExpansion
import Laughlin.StereoSpin
import Laughlin.BerryEstimate

/-! # One-particle spin moments from normalized cap areas -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}

theorem beta (i j : ℕ) :
    (∫ x in (0:ℝ)..1, x^i*(1-x)^j) =
      (i.factorial:ℝ)*j.factorial/(i+j+1).factorial := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero,mul_one,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero i),sub_zero,
      Nat.factorial_zero,Nat.cast_one,Nat.add_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
    have : 0 < (i.factorial:ℝ) := Nat.cast_pos.mpr i.factorial_pos
    field_simp
  | succ j ih =>
    have he (x : ℝ) : x^i*(1-x)^(j+1) = x^i*(1-x)^j - x^(i+1)*(1-x)^j := by ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),ih,ih,
      show i+1+j = i+(j+1) by omega,show i+(j+1) = i+j+1 by omega,
      Nat.factorial_succ (i+j+1),Nat.factorial_succ j,Nat.factorial_succ i]
    have hp : 0 < ((i+j+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    push_cast
    field_simp
    ring

theorem beta_weight (hi : i ≤ q) :
    (∫ x in Set.Ioo (0:ℝ) 1, x^i*(1-x)^(q-i)) =
    ((q:ℝ)+1)⁻¹ * sphere q i := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    beta,Nat.add_sub_of_le hi,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,sphere]
  have hh : 0 < (q.choose i:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hj : 0 < (q.factorial:ℝ) := Nat.cast_pos.mpr q.factorial_pos
  have he : (q.choose i:ℝ)*i.factorial*(q-i).factorial = q.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp
  linarith only [he]

end Laughlin.Split
