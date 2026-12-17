import Laughlin.DualExpansion
import Laughlin.DualCost

/-! # The two parity rows span the exact discarded space, including at contact -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open MeasureTheory
variable {a t s : ℝ} {l : ℕ}
open Transport.Orbital
variable {i j : ℕ} {z : ℂ} {u v : Fin (q+1) → ℂ}
open Cut

def pair (z : ℂ) : Config 2 := ![z,-z]

theorem scalar_test (u v w : Fin (q+1) → ℂ) (a : ℂ) :
    dot u (v + a • w) = dot u v + a * dot u w := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)

theorem pair_test (hq : 1 ≤ q) (hz : z^2 = (↑(s*t:ℝ):ℂ)) (hp : z ≠ 0)
    (hu : Allowed (sites (pair z)) u) :
    dot u (testRow q t 0 s) = 0 ∧ dot u (testRow q t 1 s) = 0 := by
  have h₁ : dot u (curve q (site z)) = 0 := point_excluded (sites (pair z)) q 0 u hu
  have h₂ : dot u (curve q (site (-z))) = 0 := point_excluded (sites (pair z)) q 1 u hu
  rw [even_odd q hz,scalar_test] at h₁
  rw [even_odd q ((neg_sq z).trans hz),scalar_test,mul_neg,neg_mul] at h₂
  have ha : dot u (testRow q t 0 s) = 0 := by linear_combination (h₁ + h₂)/2
  rw [ha,zero_add] at h₁
  exact ⟨ha,(mul_eq_zero.mp h₁).resolve_left (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by positivity)) hp)⟩

theorem row_origin (hi : i < q+1) (t : ℝ) : testRow q t i 0 = unit (⟨i,hi⟩ : Fin (q+1)) := by
  rw [testRow,sum_eq_single_of_mem 0 (by simp)]
  · simp [coeff,Split.mult_zero (Nat.le_of_lt_succ hi),tap,hi]
  intro j _ hj
  simp [coeff,zero_pow hj]

theorem row_excluded (hq : 1 ≤ q) (hz : z^2 = (↑(s*t:ℝ):ℂ)) (ht : 0 < t) (l : Fin 2) :
    Excluded (sites (pair z)) (testRow q t l.val s) := by
  by_cases hp : z = 0
  · subst z
    have hs : s = 0 := by
      have he : s*t = 0 := Complex.ofReal_eq_zero.mp (hz.symm.trans (by norm_num))
      exact (mul_eq_zero.mp he).resolve_right ht.ne'
    have he : pair 0 = 0 := by funext j; fin_cases j <;> simp [pair]
    rw [he,hs,row_origin (by omega)]
    exact excluded_low l.isLt
  intro u hu
  fin_cases l
  · exact (pair_test hq hz hp hu).1
  exact (pair_test hq hz hp hu).2

end Laughlin.Occupied.Polar
