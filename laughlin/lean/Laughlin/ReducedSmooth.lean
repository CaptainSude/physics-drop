import Laughlin.ReducedVector

/-! # Differentiability of the response, including at other-sector crossings -/
noncomputable section
namespace Laughlin.Transport.Reduced
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {H : Op E} {u v w x y : E}
  {D : ℝ → Op E} {f g : ℝ → E} {t : ℝ}

omit [FiniteDimensional ℝ E] in
theorem axis_diff (hf : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (fun s ↦ axis (f s)) t := by
  have ha : ContDiff ℝ 1 (axis : E → Op E) :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff).smulRight contDiff_id
  exact (ha.differentiable le_rfl _).comp t hf

theorem smooth {y : ℝ → E} (P : Plane V (D t) (f t) (g t))
    (hD : DifferentiableAt ℝ D t) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (hy : DifferentiableAt ℝ y t) :
    DifferentiableAt ℝ (fun s ↦ response V (D s) (f s) (g s) (y s)) t := by
  have hs : DifferentiableAt ℝ (fun s ↦ system V (D s) (f s) (g s)) t := by
    exact (((differentiableAt_const _).add (hD.mul_const V.starProjection)).add
      (axis_diff hf)).add (axis_diff hg)
  exact ((differentiableAt_inverse (𝕜:=ℝ) P.invertible).comp t hs).clm_apply hy

theorem mem_deriv (hf : ∀ s, f s ∈ V) (hd : DifferentiableAt ℝ f t) :
    deriv f t ∈ V := by
  have he := V.starProjection.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  rw [show V.starProjection ∘ f = f from funext fun s ↦
    Submodule.starProjection_eq_self_iff.mpr (hf s)] at he
  exact Submodule.starProjection_eq_self_iff.mp he.deriv.symm

end Laughlin.Transport.Reduced
