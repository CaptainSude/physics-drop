import Laughlin.SpectralPieces

/-! # Orthogonal decomposition and commutation with the complex structure -/
noncomputable section
namespace Laughlin.Transport.Diagonal
open Module Module.End Finset
open scoped RealInnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D J : Op E} {F : Submodule ℝ E} {H : E → ℝ}
variable (hs : Herm D)
include hs

theorem all_zero {w : E} (h : ∀ i : labels D, piece i w = 0) : w = 0 := by
  suffices w ∈ (⨆ r₀ : ℝ, eigenspace D.toLinearMap r₀)ᗮ by
    rwa [(symmetric hs).orthogonalComplement_iSup_eigenspaces_eq_bot,Submodule.mem_bot] at this
  rw [← Submodule.iInf_orthogonal]
  rw [Submodule.mem_iInf]
  intro t
  by_cases he : HasEigenvalue D.toLinearMap t
  · exact (eigenspace D.toLinearMap t).starProjection_apply_eq_zero_iff.mp (h ⟨t,Or.inr he⟩)
  have he' : eigenspace D.toLinearMap t = ⊥ := not_ne_iff.mp he
  simp [he']

theorem complete (w : E) : ∑ i : labels D, piece i w = w := by
  apply sub_eq_zero.mp
  apply all_zero hs
  intro i
  rw [map_sub,map_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [project hs i i (w := piece i w) ((space i).starProjection_apply_mem w),if_pos rfl,sub_self]
  intro j _ hj
  rw [project hs i j (w := piece j w) ((space j).starProjection_apply_mem w),if_neg hj.symm]

theorem complex (hc : ∀ x, D (J x) = J (D x)) (i : labels D) (w : E) :
    J (piece i w) = piece i (J w) := by
  have he (j : labels D) : J (piece j w) ∈ space j := by
    apply mem_eigenspace_iff.mpr
    change D _ = _
    rw [hc,mem,map_smul]
  conv_rhs => rw [← complete hs w,map_sum,map_sum]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [project hs i i (he i),if_pos rfl]
  intro j _ hj
  rw [project hs i j (he j),if_neg hj.symm]

end Laughlin.Transport.Diagonal
