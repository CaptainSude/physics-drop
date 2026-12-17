import Laughlin.HoleOld

/-! # Transporting the adjacent unpinned estimate through the isometry -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
namespace Hole
open Deletion
variable {E : Submodule ℝ (Space (q+1+1))} (h : Hole E)

theorem transport {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : G ≃ₗᵢ[ℝ] Space (q+1)) (D : G →ₗ[ℝ] Y)
    (he : ∀ w, ‖D w‖^2 = H q (f w)) (g : Gap q) : Lower D 5 := by
  intro w
  let v := (Z q).starProjection (f w)
  have hv : H q v = 0 := (zero_energy v).mpr ((Z q).starProjection_apply_mem _)
  have hu : f.symm v ∈ LinearMap.ker D := by
    apply LinearMap.mem_ker.mpr
    rw [← norm_eq_zero,← sq_eq_zero_iff]
    rw [he,f.apply_symm_apply,hv]
  refine (defect_le hu w).trans ?_
  rw [← f.norm_map (w - f.symm v),map_sub,f.apply_symm_apply]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,he]
  change defect (Z q) (f w) ^ 2 ≤ 5^2 * _
  rw [show (5:ℝ)^2 = 25 by norm_num]
  exact g _

theorem adjacent {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (F : Fock (q+1) G) (f : G ≃ₗᵢ[ℝ] Space (q+1))
    (he : ∀ w, ‖F.col (old (q+1)) w‖^2 = H q (f w)) (g : Gap q) :
    Lower (F.col (old (q+1))) 5 :=
  transport f _ he g

end Hole
end Laughlin.Occupied
