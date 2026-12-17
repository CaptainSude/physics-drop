import Laughlin.TensorUnification
import Laughlin.ExchangeLimit

/-! # Conservation of the particle sector along parallel transport -/
noncomputable section
namespace Laughlin.Transport.Assembly
open MeasureTheory Sphere Chart Real Filter Dynamics
open scoped Topology ComplexConjugate RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : Motion E} {V F : Submodule ℝ E}
  {n m : ℕ} {J : Op E} {S : Section V J n m} {x : Config m}
  {t : ℝ} {w : E}

theorem transport (h : A.w 0 ∈ A.V) (t : ℝ) : A.w t ∈ A.V := by
  let f (u) := A.V.starProjection (A.w u) - A.w u
  have hf (u) : HasDerivAt f 0 u := by
    apply ((A.V.starProjection.hasFDerivAt.comp_hasDerivAt u (A.d₃ u)).sub (A.d₃ u)).congr_deriv
    rw [Submodule.starProjection_eq_self_iff.mpr (A.mem u).1,sub_self]
  have he := is_const_of_deriv_eq_zero (fun u ↦ (hf u).differentiableAt)
    (fun u ↦ (hf u).deriv) t 0
  unfold f at he
  rw [Submodule.starProjection_eq_self_iff.mpr h,sub_self,sub_eq_zero] at he
  exact Submodule.starProjection_eq_self_iff.mp he

theorem transposed (h : ∀ v ∈ F, V.starProjection v ∈ F) {u : E} (hu : u ∈ V) :
    F.starProjection u ∈ V := by
  let y := F.starProjection u
  have hy : y ∈ F := F.starProjection_apply_mem _
  have hz : V.starProjection y ∈ F := h y hy
  have h₁ := (Submodule.sub_starProjection_mem_orthogonal (K := V) y) u hu
  have h₂ := (Submodule.sub_starProjection_mem_orthogonal (K := F) u) (y-V.starProjection y)
    (F.sub_mem hy hz)
  have h₃ := (Submodule.sub_starProjection_mem_orthogonal (K := V) y)
    (V.starProjection y) (V.starProjection_apply_mem _)
  change ⟪y - V.starProjection y,u-y⟫ = 0 at h₂
  have h₄ : ⟪y - V.starProjection y,y - V.starProjection y⟫ = 0 := by
    rw [inner_sub_right,sub_eq_zero] at h₂
    rw [inner_sub_right,← h₂,real_inner_comm u,real_inner_comm (V.starProjection y),h₁,h₃,
      sub_zero]
  have he := sub_eq_zero.mp (inner_self_eq_zero.mp h₄)
  exact Submodule.starProjection_eq_self_iff.mp he.symm

theorem kernel (D : Op E) (hs : Herm D) (hf : ∀ v, D v = 0 ↔ v ∈ F)
    (hz : ∀ v, ⟪v,D v⟫ = 0 → v ∈ F) (hn : ∀ v ∈ V, D v ∈ V)
    (u : E) (hu : u ∈ V) : F.starProjection u ∈ V := by
  refine transposed (fun v hv ↦ hz _ ?_) hu
  rw [V.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (hn _ (V.starProjection_apply_mem _)),
    hs,(hf v).mpr hv,inner_zero_left]

end Laughlin.Transport.Assembly
