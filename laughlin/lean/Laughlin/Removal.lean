import Laughlin.BlendCluster

/-!
# Removing the last occupied orbital

The tested field may have norm smaller than one. This lets us use an
unscaled discrete Fourier coefficient of the coherent annihilation field.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Resolution Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C d g : ℝ} {U : Flow S} {O : Orbitals U I X C} [MeasurableSpace Y] {ν : Measure Y}
  {A B : Op E} {w v : E}

def stepCost (C g d : ℝ) :=
  8*C*exp (-d) + Pole.attenuation (speed C) g 1 d * (16*C^4)

structure Removal (O : Orbitals U I X C) (p : I → Prop) (d : ℝ) (w v : E)
    (r : ℝ) (b c : Op E) : Prop where
  out : Annulus O p d 1 b
  inn : Annulus O p d 1 c
  adj : ∀ x y, ⟪x,b y⟫ = ⟪c x,y⟫
  extract : c w = r • v
  line : F.starProjection ((b*c) w) = ⟪w,(b*c) w⟫ • w

namespace Removal
variable {p : I → Prop} {r : ℝ} {b c : Op E}
  (h : Removal O p d w v r b c)
include h

theorem measurement (ha : Word O.f p A) (hs : Herm A) : Measurement O d 1 A (b*c) := by
  have hb : Herm (b*c) := by
    intro x y
    rw [ContinuousLinearMap.mul_apply,h.adj,real_inner_comm y ((b*c) x),
      ContinuousLinearMap.mul_apply,h.adj, real_inner_comm (c x)]
  refine ⟨hs,hb,p,1,1,A,(one_smul _ _).symm,by simpa using O.large,ha,?_,by simpa using O.large⟩
  simpa only [mul_one] using h.out.product h.inn

theorem compare (T : Interaction O ν) (hd : 0 ≤ d)
    (hg : 0 < g) (gap : S.band g) (hw : w ∈ F) (hu : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (ha : Blend O p A) (hs : Herm A) :
    r^2*|⟪v,A v⟫ - ⟪w,A w⟫| ≤ stepCost C g d := by
  have hp : ⟪w,(b*c) w⟫ = r^2 := by
    rw [ContinuousLinearMap.mul_apply,h.adj,h.extract,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    ring
  have hx : ⟪w,b (A (c w))⟫ = r^2 * ⟪v,A v⟫ := by
    rw [h.adj,h.extract,map_smul,real_inner_smul_left,real_inner_smul_right]; ring
  have hz₀ : Herm (b*c) := by
    intro x y
    rw [ContinuousLinearMap.mul_apply,h.adj,real_inner_comm y ((b*c) x),
      ContinuousLinearMap.mul_apply,h.adj,real_inner_comm (c x)]
  have hz₁ : Packet O p d 1 (b*c) := by simpa only [mul_one] using h.out.product h.inn
  have hy := ha.covariance T hz₁ hw hu hs hz₀ hd hg gap h.line
  rw [hp] at hy
  have hz := (Flow.matrix_bound w w (minus A b*c)).trans
    (mul_le_mul_of_nonneg_right (product_bound (ha.odd T h.out) h.inn.norm)
      (by positivity))
  rw [hu,one_mul,mul_one,mul_one,ContinuousLinearMap.mul_apply,
    minus,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_right,hx] at hz
  rw [ContinuousLinearMap.mul_apply] at hy
  unfold stepCost
  change _ ≤ 8*C*exp (-d) + Pole.attenuation (speed C) g 1 d * (envelope O.large).C
  rw [abs_sub_comm] at hz
  apply le_trans _ (add_le_add hz hy)
  rw [← show |r^2 * (⟪v,A v⟫-⟪w,A w⟫)| = r^2 * |⟪v,A v⟫-⟪w,A w⟫| by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)],mul_sub,
    mul_comm (r^2) ⟪w,A w⟫]
  exact abs_sub_le .. 

end Removal
end Laughlin.Transport
