import Laughlin.DualDisjoint

/-! # Even and odd decomposition of a coherent test at either square root -/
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

theorem square_root (x : ℝ) : ∃ z : ℂ, z^2 = x := by
  rcases le_total 0 x with h|h
  · exact ⟨√x,by rw [← Complex.ofReal_pow,sq_sqrt h]⟩
  exact ⟨(√(-x):ℂ)*Complex.I,by rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,
    sq_sqrt (neg_nonneg.mpr h),Complex.ofReal_neg,mul_neg_one,neg_neg]⟩

theorem row_coordinate (k : Fin (q+1)) (he : i+2*j = k.val) (hz : z^2 = (↑(s*t:ℝ):ℂ)) :
    curve q (Cut.site z) k =
    (↑(√(q.choose i)):ℂ) * z^i * testRow q t i s k := by
  have hi : 0 < (q.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn : (↑(√(q.choose i)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hi).ne'
  rw [component_at k he,curve_value]
  simp only [mono,Cut.site,Turn.pair,Bool.false_eq_true,↓reduceIte,one_pow,mul_one,
    scale,← he,coeff,Split.mult,Split.factor,sqrt_div (Nat.cast_nonneg _),pow_add,pow_mul,
    hz,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,mul_pow]
  field_simp

theorem even_odd (q : ℕ) (hz : z^2 = (↑(s*t:ℝ):ℂ)) :
    curve q (Cut.site z) = testRow q t 0 s + ((√q:ℂ) * z) • testRow q t 1 s := by
  funext k
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : k.val % 2 = 0
  · have he : 0 + 2*(k.val/2) = k.val := by omega
    rw [row_coordinate k he hz,component_off (i := 1) k (fun j ↦ by omega),mul_zero,add_zero]
    simp
  have he : 1 + 2*(k.val/2) = k.val := by omega
  rw [row_coordinate k he hz,component_off (i := 0) k (fun j ↦ by omega),zero_add]
  simp

end Laughlin.Occupied.Polar
