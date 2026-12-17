import Laughlin.ProjectionRatio

/-! # Projecting the electronic coordinate at fixed particle number -/
noncomputable section
namespace Laughlin.Motion
open Complex MeasureTheory Tracer Jets
open scoped InnerProductSpace

variable {X : Type*} {d : X → X → ℝ} {m N : ℕ} {ℓ : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {W : Config X m → ℝ}
  {Ω Ψ : Config X m → V} {f : Config X m → ℂ}
variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : Submodule ℝ H} {S : NumberSector F N m}

structure NumberMap (S : NumberSector F N m) (ω : V) where
  U : V →ₗ[ℝ] H
  sector : ∀ u, U u ∈ S.space
  inner : ∀ u v, ⟪U u,U v⟫_ℝ = (⟪u,v⟫_ℂ).re
  normalized : U ω = ‖ω‖ • S.w
  imaginary : U (I • ω) = ‖ω‖ • S.iw

namespace NumberMap
variable (B : NumberMap S (Ω A))

omit [IsScalarTower ℝ ℂ V] in
theorem norm (u) : ‖B.U u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,B.inner]
  have h : ⟪u,u⟫_ℂ = ((‖u‖^2:ℝ):ℂ) := by
    rw [ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  rw [h,ofReal_re]

theorem line_mem (z : ℂ) : B.U (z • Ω A) ∈ F := by
  have h : z • Ω A = z.re • Ω A + z.im • (I • Ω A) := by
    have he (r : ℝ) (v : V) : (r:ℂ) • v = r • v := IsScalarTower.algebraMap_smul ℂ r v
    rw [← he,← he,← mul_smul,← add_smul,Complex.re_add_im]
  rw [h,map_add,map_smul,map_smul,B.normalized,B.imaginary]
  exact F.add_mem (F.smul_mem _ (F.smul_mem _ S.ground))
    (F.smul_mem _ (F.smul_mem _ (S.complex S.ground)))

omit [IsScalarTower ℝ ℂ V] in
theorem normal (hΩ : Ω A ≠ 0) (Ψ : Config X m → V) :
    F.starProjection (B.U (residual Ω Ψ A)) = 0 := by
  let w := residual Ω Ψ A
  have he : ⟪Ω A,w⟫_ℂ = 0 := orthogonal_ratio hΩ Ψ
  have hu := (norm_ne_zero_iff.mpr hΩ)
  have h₁ := B.inner (Ω A) w
  have h₂ := B.inner (I • Ω A) w
  rw [B.normalized,real_inner_smul_left,he,zero_re] at h₁
  rw [B.imaginary,real_inner_smul_left,inner_smul_left,he,mul_zero,zero_re] at h₂
  rw [S.projection (B.sector _),NumberSector.project,(mul_eq_zero.mp h₁).resolve_left hu,
    (mul_eq_zero.mp h₂).resolve_left hu,zero_smul,zero_smul,add_zero]

theorem off (hΩ : Ω A ≠ 0) (Ψ : Config X m → V) :
    ‖residual Ω Ψ A‖^2 = ‖B.U (Ψ A)-S.project (B.U (Ψ A))‖^2 := by
  have h := B.normal hΩ Ψ
  rw [residual,Pi.sub_apply,line,map_sub,map_sub,Submodule.starProjection_eq_self_iff.mpr
    (B.line_mem (ratio Ω Ψ A)),sub_eq_zero,S.projection (B.sector _)] at h
  rw [← B.norm,residual,Pi.sub_apply,line,map_sub,h]

end NumberMap
end Laughlin.Motion
