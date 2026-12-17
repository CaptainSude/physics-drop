import Laughlin.ChordDerivative
import Laughlin.Equilibrium

/-!
# Cancelling the electron metric in the squared norm of the section

Each fermion contributes 3(n−1) powers from the Vandermonde and m
powers from the insertions. Only the factors from the pin spinors
survive integration at flux 3(n−1)+m.
-/
noncomputable section
open MeasureTheory Finset Complex
namespace Laughlin.Chart
open Tracer Tracer.Plasma

variable {n m : ℕ}

def metricProd (x : Config n) (q : ℕ) := ∏ i, metric (x i)^q

theorem metricProd_pos (x : Config n) (q : ℕ) : 0 < metricProd x q :=
  prod_pos fun _i _ ↦ pow_pos (metric_pos _) _

theorem edge_product (w : Fin n → ℝ) :
    (∏ i, ∏ j, if i < j then w i * w j else 1) = ∏ i, w i^(n-1) := by
  let r := fun i j ↦ if i < j then w i else 1
  let c := fun i j ↦ if i < j then w j else 1
  have he (i j) : (if i < j then w i * w j else 1) = r i j * c i j := by
    simp only [r,c]; split <;> simp
  simp_rw [he,prod_mul_distrib]
  rw [prod_comm (f := c),← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  have h (j) : r i j * c j i = if i ≠ j then w i else 1 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [r,c,h,h.ne,not_lt.mpr h.le]
    · simp [r,c,h]
    simp [r,c,h,h.ne',not_lt.mpr h.le]
  simp_rw [h]
  rw [← prod_filter,filter_ne,prod_const,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}

/-- Affine spinor chart, defined up to a set of zero area. -/
structure Affine (μ : Measure X) (d : X → X → ℝ) where
  point : ℂ → X
  coord : X → ℂ
  ae : ∀ᵐ x ∂μ, point (coord x) = x
  dist : ∀ z w, d (point z) (point w)^2 = chord z w

namespace Affine
variable (C : Affine μ d)
include C

theorem distance (z w : ℂ) : normSq (w-z) =
    d (C.point z) (C.point w)^2 * (metric z * metric w) := by
  rw [C.dist,chord,div_mul_cancel₀ _ (mul_pos (metric_pos _) (metric_pos _)).ne',
    ← neg_sub z w,normSq_neg]

theorem vandermonde (x : Config n) :
    normSq (∏ i, ∏ j, if i < j then (x j - x i)^3 else 1) =
    reservoir d (C.point ∘ x) * metricProd x (3*(n-1)) := by
  have h (i j) :
      normSq (if i < j then (x j - x i)^3 else 1) =
      (if i < j then d (C.point (x i)) (C.point (x j))^6 else 1) *
      (if i < j then metric (x i)^3 * metric (x j)^3 else 1) := by
    by_cases hij : i < j
    · rw [if_pos hij,if_pos hij,if_pos hij,map_pow,C.distance,mul_pow,mul_pow,← pow_mul]
    simp [hij]
  simp only [map_prod,h,Finset.prod_mul_distrib,reservoir,Function.comp_apply]
  congr 1
  have he := edge_product (fun i ↦ metric (x i)^3)
  simp only [← pow_mul] at he
  exact he

theorem hole_norm (a : Config m) (x : Config n) :
    normSq (∏ i, (holes a).eval (x i)) =
    (∏ j, insertion d (C.point (a j)) (C.point ∘ x)) * (metricProd a n * metricProd x m) := by
  simp only [holes,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    map_prod,C.distance,Finset.prod_mul_distrib]
  rw [prod_comm (f := fun i j ↦ d (C.point (a j)) (C.point (x i))^2),
    prod_comm (f := fun _i : Fin n ↦ fun j ↦ metric (a j))]
  simp only [prod_const,card_univ,Fintype.card_fin,metricProd,insertion,Function.comp_apply]

theorem wave_norm (a : Config m) (x : Config n) :
    normSq (wave a x) / metricProd x (flux n m) =
      metricProd a n * kernel d (C.point ∘ a) (C.point ∘ x) := by
  rw [wave,map_mul,C.vandermonde,C.hole_norm,div_eq_iff (metricProd_pos _ _).ne']
  have he : metricProd x (flux n m) = metricProd x (3*(n-1))*metricProd x m := by
    simp only [metricProd,flux,pow_add,prod_mul_distrib]
  rw [he,kernel]
  simp only [Function.comp_apply]
  ring

end Affine
end Laughlin.Chart
