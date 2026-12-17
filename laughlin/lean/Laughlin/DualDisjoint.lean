import Laughlin.DualRow

/-! # Disjoint supports and the exact squared lengths of the two rows -/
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

theorem beyond (h : q < i + 2*j) (s t : ℝ) : coeff q t i s j = 0 := by
  simp [coeff,Split.mult,Split.factor,Nat.choose_eq_zero_of_lt h]

theorem component_at (k : Fin (q+1)) (h : i+2*j = k.val) (s t : ℝ) :
    testRow q t i s k = coeff q t i s j := by
  rw [testRow,Finset.sum_apply,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [Pi.smul_apply,smul_eq_mul,tap_at,if_pos h,mul_one]
  intro r _ hr
  rw [Pi.smul_apply,smul_eq_mul,tap_at,if_neg (by omega),mul_zero]

theorem component_off (k : Fin (q+1)) (h : ∀ j, i+2*j ≠ k.val) (s t : ℝ) :
    testRow q t i s k = 0 := by
  rw [testRow,Finset.sum_apply]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [Pi.smul_apply,smul_eq_mul,tap_at,if_neg (h j),mul_zero]

theorem pair_component (hi : i ≤ 1) (hl : l ≤ 1) (j : ℕ) (s t : ℝ) :
    conj (coeff q t i s j:ℂ) * dot (tap q (i+2*j)) (testRow q t l s) =
      if i = l then ((coeff q t i s j : ℂ)^2) else 0 := by
  rw [Complex.conj_ofReal]
  by_cases h : i+2*j < q+1
  · rw [tap,dif_pos h,axis_left]
    by_cases he : i = l
    · subst l
      rw [if_pos rfl,component_at _ (rfl : i+2*j = _),sq]
    rw [if_neg he,component_off _ (fun u ↦ by dsimp; omega),mul_zero]
  simp [beyond (by omega : q < i+2*j)]

theorem pair_gram (hi : i ≤ 1) (hl : l ≤ 1) (q : ℕ) (s t : ℝ) :
    dot (testRow q t i s) (testRow q t l s) =
      if i = l then (Split.lengthSq q t i s:ℂ) else 0 := by
  conv_lhs => lhs; rw [testRow]
  rw [dot_left]
  simp_rw [pair_component hi hl]
  by_cases he : i = l
  · simp only [if_pos he,Split.lengthSq,Complex.ofReal_sum,Complex.ofReal_pow,coeff]
  simp [he]

end Laughlin.Occupied.Polar
