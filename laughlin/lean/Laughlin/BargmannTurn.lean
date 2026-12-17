import Laughlin.BargmannChart

/-! # Rotating raw coefficients relative to the degree of the unsplit state -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Braid

def character (n : ℕ) (t : ℝ) (j : ℕ) :=
  phase (((Rim.level 2 n:ℝ)-j)*π*t)

theorem power_phase (t : ℝ) (j : ℕ) : phase t ^ j = phase (j*t) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,ih,← phase_add,Nat.cast_succ,add_mul,one_mul]

theorem character_pow (n j : ℕ) (t : ℝ) :
    character n t j = character n t 0 * phase (-(π*t)) ^ j := by
  rw [power_phase,character,character,← phase_add]
  congr 1
  push_cast
  ring

def twist (t : ℝ) (e : Rim.Index n) := character n t (total e)

def shift (n : ℕ) (t : ℝ) : Raw n →ₗ[ℂ] Raw n :=
  Finsupp.linearCombination ℂ (fun e ↦ Finsupp.single e (twist t e))

theorem shifted {F : Type} [AddCommMonoid F] [Module ℂ F] (v : Rim.Index n → F)
    (t : ℝ) (A : Sheet n) :
    Finsupp.linearCombination ℂ v (shift n t (raw A)) =
      Finsupp.linearCombination ℂ (fun e ↦ twist t e • v e) (raw A) := by
  simp only [shift,display,map_sum,map_smul,Finsupp.linearCombination_single]

theorem turn_power (e : Rim.Index n) (z : Config n) (u : ℂ) :
    Rim.power e (u • z) = u^(total e) * Rim.power e z := by
  rw [total,Rim.power,Rim.power,← prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib]

theorem turn_value (x : exterior n) (t : ℝ) (z : Config n) :
    poly n (shift n t x.val) z = character n t 0 * poly n x.val (phase (-(π*t)) • z) := by
  rw [← page_raw x,poly,shifted,display,display,Finset.sum_apply,Finset.sum_apply,mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [Pi.smul_apply,smul_eq_mul,turn_power,twist,character_pow n (total e) t]
  ring

def turn (n : ℕ) (t : ℝ) : exterior n →ₗ[ℂ] exterior n :=
  ((shift n t).domRestrict (exterior n)).codRestrict (exterior n) (by
    intro x
    change Occupied.Print.Alternating (poly n (shift n t x.val))
    intro z i j hij
    rw [turn_value,turn_value]
    have he : poly n x.val (phase (-(π*t)) • (z ∘ Equiv.swap i j)) =
        -poly n x.val (phase (-(π*t)) • z) := x.property (phase (-(π*t)) • z) i j hij
    rw [he,mul_neg])

end Laughlin.Bargmann
