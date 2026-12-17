import Laughlin.CutSum

/-! # Normalizing the total-degree polynomial in a rectangular row -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)
open Jets.Axis
variable (u v : ℕ → ℂ)

def term (q : ℕ) (x : X) (i j : ℕ) :=
  (↑(√q):ℂ)⁻¹ * Split.field B o (2*q-2) (i+j-1) x *
    ((j:ℂ) - i) * ((↑(√(q.choose i : ℝ)):ℂ) * u i) *
      ((↑(√(q.choose j : ℝ)):ℂ) * v j)

theorem support (q : ℕ) (x i j) (ht : term B o u v q x i j ≠ 0) :
    i ≤ q ∧ j ≤ q ∧ i ≠ j := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    simp [term,Nat.choose_eq_zero_of_lt h] at ht
  · by_contra! h
    simp [term,Nat.choose_eq_zero_of_lt h] at ht
  rintro rfl
  simp [term] at ht

theorem measure_row (hq : 1 ≤ q) (x) :
    (∑ l, ψ B o (2*q-2) l x * Axis.row q u v l.val) =
      ∑ i : Fin (q+1), ∑ j : Fin (q+1), term B o u v q x i.val j.val := by
  rw [← diagonals _ (support B o u v q x)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Axis.row,sum_div,mul_sum]
  have hl := Nat.le_of_lt_succ l.isLt
  have hn : (↑(√(↑((2*q-2).choose l.val):ℝ)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hl)).ne'
  refine sum_congr rfl fun p hp ↦ ?_
  rw [term,mem_antidiagonal.mp hp,Nat.add_sub_cancel,ψ,scale,Axis.Z_eq hq hl,
    sqrt_mul (by positivity),Complex.ofReal_mul]
  field_simp

end Laughlin.Occupied.Cut
