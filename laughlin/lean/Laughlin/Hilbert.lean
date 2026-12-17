import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Restricting a singular value bound to the surviving subspace

We use the real inner product (the real part in a complex Fock space). All maps and
subspaces in this file are finite dimensional. No choice of particle-number sector
or uniform bound on the dimension is needed.

The key observation is that one can project the **adjoint** directly. There is no
need to invoke the continuity of a pseudoinverse under perturbations.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Laughlin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Distance to a linear constraint space. -/
def defect (F : Submodule ℝ E) (x : E) : ℝ := ‖x - F.starProjection x‖

@[simp] theorem defect_of_mem {F : Submodule ℝ E} {x : E} (hx : x ∈ F) :
    defect F x = 0 := by
  simp [defect, Submodule.starProjection_eq_self_iff.mpr hx]

theorem defect_le {F : Submodule ℝ E} {w : E} (hw : w ∈ F) (x : E) :
    defect F x ≤ ‖x - w‖ := by
  unfold defect
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : F)

/-- A compressed adjoint can be represented by any map having the right
matrix elements on F. -/
def AdjointOn (F : Submodule ℝ E) (B D : E →ₗ[ℝ] E) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, ⟪B u, v⟫ = ⟪u, D v⟫

/-- From a one-pin gap on the complement of the kernel, deduce a lower
bound for the adjoint on the actual range. -/
theorem dual_lower {F : Submodule ℝ E} {B D : E →ₗ[ℝ] E} {K : ℝ}
    (ha : AdjointOn F B D)
    (hp : ∀ u ∈ F, B u ∈ F)
    (hg : ∀ u ∈ F, defect (F ⊓ LinearMap.ker B) u ≤ K * ‖B u‖)
    {w : E} (hw : w ∈ F) : ‖B w‖ ≤ K * ‖D (B w)‖ := by
  let L := F ⊓ LinearMap.ker B
  let u := w - L.starProjection w
  have hL : L.starProjection w ∈ F ⊓ LinearMap.ker B := L.starProjection_apply_mem w
  have hu : u ∈ F := F.sub_mem hw hL.1
  have hBu : B u = B w := by
    unfold u
    rw [map_sub, LinearMap.mem_ker.mp hL.2, sub_zero]
  by_cases hz : B w = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    ‖B w‖ * ‖B w‖ = ⟪B u, B w⟫ := by rw [hBu, real_inner_self_eq_norm_mul_norm]
    _ = ⟪u, D (B w)⟫ := ha u hu _ (hp w hw)
    _ ≤ ‖u‖ * ‖D (B w)‖ := real_inner_le_norm _ _
    _ ≤ (K * ‖B w‖) * ‖D (B w)‖ := mul_le_mul_of_nonneg_right (hg w hw) (norm_nonneg _)
    _ = ‖B w‖ * (K * ‖D (B w)‖) := by ring

/-- The converse on F needs only information on the actual image of F.
The adjoint is projected back to F before its norm is taken.
This includes the degenerate case of zero image. -/
theorem restrict_lower {F : Submodule ℝ E} {B D : E →ₗ[ℝ] E} {K : ℝ}
    (hK : 0 ≤ K)
    (ha : ∀ u ∈ F, ∀ v ∈ F, ⟪B u, B v⟫ = ⟪u, D (B v)⟫)
    (hg : ∀ v ∈ F, ‖B v‖ ≤ K * ‖F.starProjection (D (B v))‖)
    {w : E} (hw : w ∈ F) : defect (F ⊓ LinearMap.ker B) w ≤ K * ‖B w‖ := by
  let T := F.starProjection.toLinearMap.comp (D.comp B)
  let S := F.map T
  let x := S.starProjection w
  have hS : x ∈ F.map T := S.starProjection_apply_mem w
  obtain ⟨v, hv, hvx⟩ := Submodule.mem_map.mp hS
  change F.starProjection (D (B v)) = x at hvx
  have hx : x ∈ F := hvx ▸ F.starProjection_apply_mem (D (B v))
  have hid : ∀ u ∈ F, ∀ z ∈ F, ⟪u, T z⟫ = ⟪B u, B z⟫ := by
    intro u hu z hz
    change ⟪u, F.starProjection (D (B z))⟫ = _
    rw [← F.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hu,
      ha u hu z hz]
  have hsub : w - x ∈ F := F.sub_mem hw hx
  have hzero : B (w - x) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hid _ hsub _ hsub]
    exact Submodule.starProjection_inner_eq_zero (K := S) w _ (Submodule.mem_map.mpr
      ⟨w - x, hsub, rfl⟩)
  have hBx : B x = B w := by
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  refine (defect_le (F := F ⊓ LinearMap.ker B)
    (w := w - x) ⟨hsub, LinearMap.mem_ker.mpr hzero⟩ w).trans ?_
  rw [sub_sub_cancel]
  by_cases h : x = 0
  · rw [h, norm_zero]; exact mul_nonneg hK (norm_nonneg _)
  have hb := hg v hv
  rw [hvx] at hb
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  calc
    ‖x‖ * ‖x‖ = ⟪x, T v⟫ := by rw [show T v = x from hvx, real_inner_self_eq_norm_mul_norm]
    _ = ⟪B x, B v⟫ := hid x hx v hv
    _ ≤ ‖B w‖ * ‖B v‖ := by rw [hBx]; exact real_inner_le_norm _ _
    _ ≤ ‖B w‖ * (K * ‖x‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = K * ‖B w‖ * ‖x‖ := by ring

end Laughlin
