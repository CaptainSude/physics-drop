import Laughlin.DilationFactors

/-!
# Homogeneity of all pairs at once

We use the symmetric product over *ordered* pairs with exponent three.
Each copy of a vertex contributes n−1 times in each of the two slots.
-/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Filter Tracer Tracer.Six Set
open scoped ENNReal ComplexConjugate

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {z w : ℂ} {r s : ℝ}
namespace Dilation
variable {t : ℝ}
open Tracer.Plasma Finset
variable {n m : ℕ} {l k : ℝ}


def pairExponent (l x y : ℝ) := ((l-x-y)/2)*3

theorem off_diagonal (l : ℝ) (f : Fin n → ℝ) :
    (∑ i, ∑ j, if i = j then 0 else pairExponent l (f i) (f j)) =
    3*(n-1)*(n* l / 2 - ∑ i, f i) := by
  have row (i : Fin n) :
      (∑ j, if i = j then 0 else pairExponent l (f i) (f j)) =
      (∑ j, pairExponent l (f i) (f j))-pairExponent l (f i) (f i) := by
    have he (j) : (if i = j then 0 else pairExponent l (f i) (f j)) =
        pairExponent l (f i) (f j) - (if i = j then pairExponent l (f i) (f i) else 0) := by
      by_cases h : i = j <;> simp [h]
    simp_rw [he,sum_sub_distrib]
    simp
  simp_rw [row]
  simp only [pairExponent,div_eq_mul_inv,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← sum_mul,← mul_sum]
  ring

theorem pair_factor (B : Axes μ d R) (ht : 0 < t) (a : X) (x : Fin n → X) (i j) :
    (if i = j then (1:ℝ) else d ((move B a t ∘ x) i) ((move B a t ∘ x) j)^3) =
    exp (if i = j then 0 else pairExponent (log t) (shift d a t (x i)) (shift d a t (x j))) *
      (if i = j then 1 else d (x i) (x j)^3) := by
  by_cases h : i = j
  · simp [h]
  rw [if_neg h,if_neg h,if_neg h,Function.comp_apply,Function.comp_apply,
    scaled B ht,mul_pow,← exp_nat_mul,pairExponent,Nat.cast_ofNat,mul_comm (3:ℝ)]

theorem product_pairs (B : Axes μ d R) (ht : 0 < t) (a : X) (x : Fin n → X) :
    reservoir d (move B a t ∘ x) =
    exp (3*(n-1)*(n*log t/2-total d a t x)) * reservoir d x := by
  rw [reservoir_full B.area,reservoir_full B.area]
  simp_rw [pair_factor B ht,prod_mul_distrib]
  simp_rw [← exp_sum]
  rw [off_diagonal,total]

end Dilation
end Laughlin.Sphere
