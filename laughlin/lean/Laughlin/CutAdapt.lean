import Laughlin.CutUnitary

/-! # From orthonormal chart polynomials to an adapted unitary -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Polynomial Axis
variable {S : ℝ} {p : Fin n → ℂ[X]}

def adapt (hS : 0 ≤ S) (ho : Ortho q S p) : OneBody n →ₗᵢ[ℂ] OneBody (q+1) where
  toLinearMap := (encode q S).comp ((mix p id).comp (WithLp.linearEquiv 2 ℂ _).toLinearMap)
  norm_map' x := by
    change ‖encode q S (mix p id x.ofLp)‖ = _
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [encode_norm _ hS,ho,EuclideanSpace.norm_sq_eq]
    rfl

theorem adapt_basis (hS : 0 ≤ S) (ho : Ortho q S p) (i) :
    adapt hS ho (EuclideanSpace.single i 1) = encode q S (p i) := by
  change encode q S (∑ j, C (EuclideanSpace.single i (1:ℂ) j) * p j) = _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  exact fun j _ h ↦ by simp [h]

theorem basis_dot (hS : 0 ≤ S) (ho : Ortho q S p) (i j : Fin n) :
    dot (dual q (orbital q S (p i))) (dual q (orbital q S (p j))) =
      if i = j then 1 else 0 := by
  have he := (adapt hS ho).inner_map_map (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  rw [adapt_basis,adapt_basis,herm,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,
    map_one,one_mul,if_congr (eq_comm (a := j)) rfl rfl] at he
  rw [← he,dot,dot]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [dual,dual,starRingEnd_self_apply,mul_comm]
  rfl

theorem adapted (h : n ≤ q+1) (hS : 0 ≤ S) (ho : Ortho q S p) :
    ∃ P : Columns (q+1), ∀ i, P.U (Fin.castLE h i) = dual q (orbital q S (p i)) :=
  complete _ (basis_dot hS ho) (Fin.castLEEmb h)

end Laughlin.Occupied.Cut
