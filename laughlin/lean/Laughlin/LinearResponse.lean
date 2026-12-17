import Laughlin.SpinModel
import Laughlin.SphericalProbe

/-!
# Superposition of pin responses without a phase convention

A differentiable choice of normalized state need not be parallel.
Its projection into the ground space makes no contribution to
the derivative of a self-adjoint, number-preserving observation.
-/
noncomputable section
namespace Laughlin
open Finset
open scoped RealInnerProductSpace
variable {E α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]

namespace Resolution
variable {H : E → ℝ} {F : Submodule ℝ E} (S : Resolution α H F)
  {g : ℝ} (hg : S.band g) (hp : 0 < g)

theorem reduced_proj (i : α) (x) : S.P i (S.reduced x) = (S.ω i)⁻¹ • S.P i x := by
  rw [reduced,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,S.compose,if_pos rfl]
  · intro j _ hji; rw [map_smul,S.compose,if_neg hji.symm,smul_zero]
  simp

theorem inj (x y : E) (he : ∀ i, S.P i x = S.P i y) : x = y :=
  (S.complete x).symm.trans ((sum_congr rfl (fun i _ ↦ he i)).trans (S.complete y))

include hg hp

theorem solve {W : E →ₗ[ℝ] E} {w : E} (hz : F.starProjection (W w) = 0) :
    S.Variation w W (-S.reduced (W w)) := by
  constructor
  · rw [← S.ground,map_neg,S.reduced_proj,S.atZero,inv_zero,zero_smul,neg_zero]
  apply S.inj
  intro i
  rw [map_add,S.generator_project,map_neg,S.reduced_proj,map_zero]
  by_cases hi : i = 0
  · rw [hi,S.atZero,S.ground,hz,zero_smul,zero_add]
  have he := (hp.trans_le (hg i hi)).ne'
  rw [smul_neg,smul_smul,mul_inv_cancel₀ he,one_smul,neg_add_cancel]

theorem split {m : ℕ} {W : Fin m → E →ₗ[ℝ] E} {w y : E}
    (hs : S.generator y + ∑ i, W i w = 0) :
    y = (∑ i, -S.reduced (W i w)) + F.starProjection y := by
  apply S.inj
  intro i
  rw [map_add,map_sum]
  simp_rw [map_neg,S.reduced_proj]
  by_cases hi : i = 0
  · simp [hi,S.atZero,S.ground]
    exact (Submodule.starProjection_eq_self_iff.mpr (F.starProjection_apply_mem y)).symm
  have hg' := S.zero_on_ground (F.starProjection_apply_mem y) hi
  rw [hg',add_zero,Finset.sum_neg_distrib,← Finset.smul_sum,← map_sum,
    eq_neg_of_add_eq_zero_right hs,map_neg,S.generator_project,smul_neg,neg_neg,
    smul_smul,inv_mul_cancel₀ (hp.trans_le (hg i hi)).ne',one_smul]

end Resolution

namespace Lab
variable {n m : ℕ} {K : ℝ} {s : Scale} {L : Lab E α β n m K}

def change (O : E →ₗ[ℝ] E) (w y : E) := ⟪y,O w⟫ + ⟪w,O y⟫

structure Observable (L : Lab E α β n m K) (O : E →ₗ[ℝ] E) : Prop where
  sym : ∀ x, ⟪L.sector.w,O x⟫ = ⟪O L.sector.w,x⟫
  number : O L.sector.w ∈ L.sector.space
  real : ⟪L.sector.iw,O L.sector.w⟫ = 0

theorem Observable.split {O : E →ₗ[ℝ] E} (h : L.Observable O)
    {W : Fin m → E →ₗ[ℝ] E} {y : E}
    (hg : L.pinned.band (Electronic.threshold K m))
    (h₀ : ⟪L.sector.w,y⟫ = 0)
    (hs : L.pinned.generator y + ∑ i, W i L.sector.w = 0) :
    change O L.sector.w y =
    ∑ i, change O L.sector.w (-L.pinned.reduced (W i L.sector.w)) := by
  have he := L.pinned.split hg (Electronic.threshold_pos L.M.one_le) hs
  have hx (x) : change O L.sector.w x = 2*⟪x,O L.sector.w⟫ := by
    rw [change,h.sym,real_inner_comm (O L.sector.w),two_mul]
  simp only [hx,← Finset.mul_sum,← sum_inner]
  conv => lhs; rw [he]
  rw [inner_add_left,Submodule.inner_starProjection_left_eq_right,
    L.sector.line h.number h.real,real_inner_smul_right,real_inner_comm L.sector.w,
    h₀,mul_zero,add_zero]

end Lab
end Laughlin
