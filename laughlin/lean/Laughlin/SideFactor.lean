import Laughlin.RowParseval
import Laughlin.SoftGap

/-! # The two terms of the first excited mode in a monomial chart -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real Jets
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)

def a (q i : ℕ) (x : X) : ℂ :=
  i * B.v o x ^ (i-1) * h d o x ^ (q-i)

def b (q i : ℕ) (x : X) : ℂ :=
  (↑(q-i:ℕ):ℂ) * B.v o x ^ i * h d o x ^ (q-i-1)

def side (q i : ℕ) (x : X) :=
  a B o q i x * conj (h d o x) - b B o q i x * conj (B.v o x)

theorem mode (p : Fin (q+1)) (x) :
    pack (excited q (ray B o x)) p =
      ((scale p:ℂ) * (↑(√q):ℂ)⁻¹) * side B o q p.val x := by
  rw [first_mode]
  simp only [side,a,b,tangent,mate,Transport.Orbital.ray,↓reduceIte,Bool.false_eq_true]
  ring

theorem ah (q i : ℕ) (hi' : i ≤ q) (x : X) :
    a B o q i x * h d o x = i * Split.field B o q (i-1) x := by
  by_cases hi : 0 < i
  · rw [a,Split.field,show q-(i-1) = q-i+1 by omega,pow_succ]
    ring
  simp [a,show i = 0 by omega]

theorem av (q i : ℕ) (x : X) :
    a B o q i x * B.v o x = i * Split.field B o q i x := by
  by_cases hi : 0 < i
  · rw [a,Split.field]
    conv_rhs => arg 2; arg 1; rw [← Nat.sub_add_cancel hi,pow_succ]
    ring
  simp [a,show i = 0 by omega]

theorem bh (q i : ℕ) (x : X) :
    b B o q i x * h d o x = (↑(q-i:ℕ):ℂ) * Split.field B o q i x := by
  by_cases hi : i < q
  · rw [b,Split.field,mul_assoc _ (_ ^ _),← pow_succ,Nat.sub_add_cancel (by omega),mul_assoc]
  simp [b,show q-i = 0 by omega]

theorem bv (q i : ℕ) (x : X) :
    b B o q i x * B.v o x = (↑(q-i:ℕ):ℂ) * Split.field B o q (i+1) x := by
  rw [b,Split.field,pow_succ,Nat.sub_sub]
  ring

end Laughlin.Occupied.Cut
