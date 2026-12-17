import Laughlin.SideGram

/-! # Matrix elements of either orbital against any unit column -/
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
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem norm_int {f : X → ℝ} (hf : Integrable (fun x ↦ (f x : ℂ)) μ) :
    Integrable f μ := by
  exact hf.re

def test (r : Bool) (u : Fin (q+1) → ℂ) (x : X) :=
  ‖Occupied.dot u (spin B o q r x)‖^2

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem terms (r : Bool) (u : Fin (q+1) → ℂ) (x) :
    (test B o r u x:ℂ) =
      ∑ i, ∑ j, (conj (spin B o q r x i) * spin B o q r x j) * (u i * conj (u j)) := by
  rw [test,Complex.sq_norm,← Complex.mul_conj,Occupied.dot]
  simp only [map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [IsProbabilityMeasure ν] in
theorem integrable (r : Bool) (u : Fin (q+1) → ℂ) : Integrable (test B o r u) μ := by
  apply norm_int
  simp_rw [terms]
  exact integrable_finset_sum univ fun i _ ↦ integrable_finset_sum univ fun j _ ↦
    (spin_int B o r i j).mul_const _

theorem mean (hq : 2 ≤ q) (r : Bool) {u : Fin (q+1) → ℂ} (hu : Occupied.dot u u = 1) :
    (∫ x, test B o r u x ∂μ) = 1 / ((q:ℝ)+1) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,one_div,← mul_one (↑(((q:ℝ)+1)⁻¹):ℂ),← hu,Occupied.dot,mul_sum]
  simp_rw [terms]
  rw [integral_finset_sum univ (fun i _ ↦ integrable_finset_sum univ
    (fun j _ ↦ (spin_int B o r i j).mul_const (u i * conj (u j))))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum univ (fun j _ ↦ (spin_int B o r i j).mul_const (u i * conj (u j))),
    sum_eq_single_of_mem i (mem_univ _)]
  · rw [integral_mul_const,spin_orth B o hq,if_pos rfl,mul_comm (u i)]
  intro j _ h
  rw [integral_mul_const,spin_orth B o hq,if_neg h.symm,zero_mul]

end Laughlin.Occupied.Cut
