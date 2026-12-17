import Laughlin.OccupationOverlap

/-! # A vector Parseval identity for both orbital and pair annihilation -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem gram (w : Fin (q+1) → G) (x : X) :
    (↑(‖∑ i, ψ B o q i x • w i‖^2):ℂ) =
      ∑ i, ∑ j, (conj (ψ B o q i x) * ψ B o q j x) * inner ℂ (w i) (w j) := by
  have he (y : G) : inner ℂ y y = (‖y‖:ℂ)^2 := inner_self_eq_norm_sq_to_K y
  rw [Complex.ofReal_pow,← he,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [_root_.inner_sum]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_left,inner_smul_right,mul_assoc]

theorem parseval (w : Fin (q+1) → G) :
    (∫ x, ‖∑ i, ψ B o q i x • w i‖^2 ∂μ) =
      ((q:ℝ)+1)⁻¹ * ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  simp_rw [gram]
  rw [integral_finset_sum univ (fun i _ ↦ integrable_finset_sum univ
    (fun j _ ↦ (ψ_finite B o i j).mul_const (inner ℂ (w i) (w j))))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum univ (fun j _ ↦ (ψ_finite B o i j).mul_const (inner ℂ (w i) (w j))),
    sum_eq_single_of_mem i (mem_univ _)]
  · have he : inner ℂ (w i) (w i) = (‖w i‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
    rw [integral_mul_const,ψ_orth,if_pos rfl,he,Complex.ofReal_pow]
  intro j _ h
  rw [integral_mul_const,ψ_orth,if_neg h.symm,zero_mul]

end Laughlin.Occupied
