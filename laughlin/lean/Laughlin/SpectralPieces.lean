import Laughlin.AssemblySection
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The finite spectral pieces, retaining zero in the index set -/
noncomputable section
namespace Laughlin.Transport.Diagonal
open Module Module.End Finset
open scoped RealInnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D J : Op E} {F : Submodule ℝ E} {H : E → ℝ}

/-- All eigenvalues, together with a distinguished zero even if the
operator is invertible. The type lives in the bottom universe. -/
def labels (D : Op E) := ↥(insert (0:ℝ) {t : ℝ | HasEigenvalue D.toLinearMap t})

instance (D : Op E) : Fintype (labels D) :=
  (Set.Finite.insert 0 (finite_hasEigenvalue D.toLinearMap)).fintype

instance (D : Op E) : Zero (labels D) := ⟨⟨0,Or.inl rfl⟩⟩

def space (i : labels D) := eigenspace D.toLinearMap i.val
def piece (i : labels D) := (space i).starProjection

theorem mem (i : labels D) (w : E) : D (piece i w) = i.val • piece i w :=
  mem_eigenspace_iff.mp ((space i).starProjection_apply_mem w)

theorem active (i : labels D) (hi : i ≠ 0) : ∃ x, piece i x ≠ 0 := by
  have h : HasEigenvalue D.toLinearMap i.val :=
    i.property.resolve_left (fun e ↦ hi (Subtype.ext e))
  obtain ⟨v,hv,hne⟩ := h.exists_hasEigenvector
  exact ⟨v,(Submodule.starProjection_eq_self_iff.mpr (show v ∈ space i from hv)).trans_ne hne⟩

variable (hs : Herm D) {i j : labels D}
include hs

omit [FiniteDimensional ℝ E] in
theorem symmetric : D.toLinearMap.IsSymmetric := fun u v ↦ (hs u v).symm

omit [FiniteDimensional ℝ E] in
theorem other (h : i ≠ j) {u} (hu : u ∈ space j) : u ∈ (space i)ᗮ := by
  intro v hv
  exact (symmetric hs).orthogonalFamily_eigenspaces (fun e ↦ h (Subtype.ext e))
    ⟨v,hv⟩ ⟨u,hu⟩

theorem project (i j : labels D) {w} (hw : w ∈ space j) :
    piece i w = if i = j then w else 0 := by
  split
  · next he => exact Submodule.starProjection_eq_self_iff.mpr (he.symm ▸ hw)
  next he => exact (space i).starProjection_apply_eq_zero_iff.mpr (other hs he hw)

end Laughlin.Transport.Diagonal
