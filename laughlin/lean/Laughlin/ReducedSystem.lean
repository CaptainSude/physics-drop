import Laughlin.ExactGround

/-! # Extending the sector Hamiltonian by the identity off the sector and on its kernel -/
noncomputable section
namespace Laughlin.Transport.Reduced
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {H : Op E} {u v w x y : E}
  {D : ℝ → Op E} {f g : ℝ → E} {t : ℝ}

/-- The two orthonormal columns span the nullspace in the chosen sector.
There is no condition on the kernel outside the sector. -/
structure Plane (V : Submodule ℝ E) (H : Op E) (u v : E) : Prop where
  symmetric : Herm H
  stable : ∀ w ∈ V, H w ∈ V
  first : u ∈ V
  second : v ∈ V
  norm : ‖u‖ = 1
  unit : ‖v‖ = 1
  orth : ⟪u,v⟫ = 0
  zero : H u = 0
  zero' : H v = 0
  span : ∀ w ∈ V, H w = 0 → ∃ a b : ℝ, w = a • u + b • v

def axis (w : E) : Op E := (innerSL ℝ w).smulRight w

def system (V : Submodule ℝ E) (H : Op E) (u v : E) : Op E :=
  1 - V.starProjection + H * V.starProjection + axis u + axis v

theorem action (w : E) :
    system V H u v w = w - V.starProjection w + H (V.starProjection w) +
      ⟪u,w⟫ • u + ⟪v,w⟫ • v := rfl

namespace Plane
variable (P : Plane V H u v)
include P

theorem sector (hy : y ∈ V) (he : system V H u v x = y) : x ∈ V := by
  have hp := V.starProjection_apply_mem x
  have hx : x = y - ⟪v,x⟫ • v - ⟪u,x⟫ • u - H (V.starProjection x) + V.starProjection x := by
    rw [← he,action]
    abel
  rw [hx]
  exact V.add_mem (V.sub_mem (V.sub_mem (V.sub_mem hy (V.smul_mem _ P.second))
    (V.smul_mem _ P.first)) (P.stable _ hp)) hp

theorem solve (hy : y ∈ V) (hu : ⟪u,y⟫ = 0) (hv : ⟪v,y⟫ = 0)
    (he : system V H u v x = y) : x ∈ V ∧ ⟪u,x⟫ = 0 ∧ ⟪v,x⟫ = 0 ∧ H x = y := by
  have hx := P.sector hy he
  rw [action,Submodule.starProjection_eq_self_iff.mpr hx,sub_self,zero_add] at he
  have h₁ : ⟪u,x⟫ = 0 := by
    rw [← he,inner_add_right,inner_add_right,P.symmetric,P.zero,inner_zero_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,P.norm,real_inner_smul_right,P.orth] at hu
    simpa using hu
  have h₂ : ⟪v,x⟫ = 0 := by
    rw [← he,h₁,zero_smul,add_zero,inner_add_right,P.symmetric,P.zero',inner_zero_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,P.unit] at hv
    simpa using hv
  exact ⟨hx,h₁,h₂,by simpa only [h₁,h₂,zero_smul,add_zero] using he⟩

end Plane
end Laughlin.Transport.Reduced
