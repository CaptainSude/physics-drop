import Laughlin.SpectralReconstruct

/-! # Spectral and flow data determined by the Hamiltonian -/
noncomputable section
namespace Laughlin.Transport.Diagonal
open Module Module.End Finset
open scoped RealInnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D J : Op E} {F : Submodule ℝ E} {H : E → ℝ}
variable (hs : Herm D) (hf : ∀ x, D x = 0 ↔ x ∈ F) (he : ∀ x, ⟪x,D x⟫ = H x)

omit [FiniteDimensional ℝ E] in
theorem bottom (hf : ∀ x, D x = 0 ↔ x ∈ F) : space (0 : labels D) = F := by
  ext x
  rw [space,mem_eigenspace_iff,show (0 : labels D).val = 0 from rfl,zero_smul]
  exact hf x

def source (hs : Herm D) (hf : ∀ x, D x = 0 ↔ x ∈ F) (he : ∀ x, ⟪x,D x⟫ = H x) :
    Resolution (labels D) H F where
  P i := (piece i).toLinearMap
  ω i := i.val
  atZero := rfl
  ground w := by
    change (space (0 : labels D)).starProjection w = _
    rw [bottom hf]
  off i hi x := by
    rw [← bottom hf]
    exact other hs hi.symm ((space i).starProjection_apply_mem x)
  sym i := (space i).inner_starProjection_left_eq_right
  complete := complete hs
  active := active
  eigen i x := by
    change H (piece i x) = i.val * ‖piece i x‖^2
    rw [← he,mem,real_inner_smul_right,real_inner_self_eq_norm_sq]
  compose i j x := project hs i j ((space j).starProjection_apply_mem x)

theorem operator : hamiltonian (source hs hf he) = D := by
  ext w
  change ∑ i : labels D, i.val • piece i w = D w
  conv_rhs => rw [← complete hs w,map_sum]
  exact sum_congr rfl fun i _ ↦ (mem i w).symm

def flow (hs : Herm D) (hf : ∀ x, D x = 0 ↔ x ∈ F) (he : ∀ x, ⟪x,D x⟫ = H x)
    (J : Op E) (hsq : ∀ x, J (J x) = -x) (hu : ∀ x y, ⟪J x,J y⟫ = ⟪x,y⟫)
    (hc : ∀ x, D (J x) = J (D x)) : Flow (source hs hf he) where
  J := J
  square := hsq
  unitary := hu
  complex := complex hs hc

end Laughlin.Transport.Diagonal
