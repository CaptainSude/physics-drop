import Laughlin.CutChart

/-! # In homogeneous coordinates a zero at infinity contributes a full factor -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Polynomial Axis
variable {S : ℝ} {p : ℂ[X]} {r : Pair} {A : Fin m → X}

def rays (A : Fin m → X) (i) := Transport.Orbital.ray B o (A i)

theorem linear_factor (S : ℝ) (x) :
    ∃ c : ℂ, ∀ r : Pair, r false ≠ 0 →
      r false * (B.factor S o x).eval (coord S r) =
        c * cross (Transport.Orbital.ray B o x) r := by
  by_cases hx : d o x = 1
  · have he : B.v o x ≠ 0 := norm_ne_zero_iff.mp (by rw [B.norm,hx]; norm_num)
    refine ⟨-(B.v o x)⁻¹,fun r _ ↦ ?_⟩
    simp [Axes.factor,hx,Occupied.cross,Transport.Orbital.ray,h,he]
  have hn : h d o x ≠ 0 := Complex.ofReal_ne_zero.mpr
    (height_pos ((B.area.area o).nn x) ((B.area.unit ..).lt_of_ne hx)).ne'
  refine ⟨(√S:ℂ) / h d o x,fun r hr ↦ ?_⟩
  simp only [Axes.factor,if_neg hx,eval_sub,eval_X,eval_C,Axes.root,coord,
    Occupied.cross,Transport.Orbital.ray,↓reduceIte,Bool.false_eq_true]
  field_simp

theorem homogenize (S : ℝ) (A : Fin m → X) :
    ∃ c : ℂ, ∀ r : Pair, r false ≠ 0 →
      r false^m * (B.divisor S o A).eval (coord S r) =
        c * factors (rays B o A) r := by
  choose c hc using linear_factor B o S
  refine ⟨∏ i, c (A i),fun r hr ↦ ?_⟩
  rw [Axes.divisor,eval_prod,factors,← prod_mul_distrib]
  simp_rw [rays,← hc _ r hr,prod_mul_distrib,prod_const,card_fin]

theorem degree (S : ℝ) (A : Fin m → X) : (B.divisor S o A).natDegree ≤ m := by
  apply (natDegree_prod_le ..).trans
  apply le_trans (b := ∑ _l : Fin m, (1:ℕ))
  · apply sum_le_sum
    intro l _
    unfold Axes.factor
    split <;> simp
  simp

end Laughlin.Occupied.Cut
