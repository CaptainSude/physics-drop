import Laughlin.SplitChain

/-!
# Controlling a change of ground space

A global angular momentum operator may be large. The part of it
leaving the ground space controls the term of first order. A small
step absorbs the full angular operator in the quadratic term.
-/
noncomputable section
namespace Laughlin.Split
open Transport Set Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}

theorem projected (W : Submodule ℝ E) (x) : ‖W.starProjection x‖ ≤ ‖x‖ :=
  (W.starProjection.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _)
    W.starProjection_norm_le)

theorem mixed (hy : y ∈ Wᗮ) (z : E) : ⟪y,z⟫ ≤ ‖y‖ * defect W z := by
  have he : ⟪y,W.starProjection z⟫ = 0 := by
    rw [← W.inner_starProjection_left_eq_right,W.starProjection_apply_eq_zero_iff.mpr hy,
      inner_zero_left]
  have h := real_inner_le_norm y (z - W.starProjection z)
  rwa [inner_sub_right,he,sub_zero] at h

theorem angular_step (hM : Herm M) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (small : ‖M‖ * d ≤ 1) (he : defect W x ≤ L*d*‖x‖)
    (ht : defect W (M (W.starProjection x)) ≤ L * ‖W.starProjection x‖) :
    ⟪x,M x⟫ ≤ ⟪W.starProjection x,M (W.starProjection x)⟫ + 3*L^2*d*‖x‖^2 := by
  let y := W.starProjection x
  let z := x-y
  have hz : ‖z‖ ≤ L*d*‖x‖ := he
  have ha : ⟪z,M y⟫ ≤ L^2*d*‖x‖^2 := by
    apply (mixed (W.sub_starProjection_mem_orthogonal x) (M y)).trans
    exact (mul_le_mul hz (ht.trans (mul_le_mul_of_nonneg_left (projected W x) hL))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hb : ⟪z,M z⟫ ≤ L^2*d*‖x‖^2 := by
    apply (real_inner_le_norm ..).trans
    apply (mul_le_mul hz ((M.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right small
      (show 0 ≤ L^2*d*‖x‖^2 by positivity)]
  have hh : ⟪y,M z⟫ = ⟪z,M y⟫ := by rw [hM,real_inner_comm]
  have h : ⟪x,M x⟫ = ⟪y,M y⟫ + ⟪z,M y⟫ + ⟪y,M z⟫ + ⟪z,M z⟫ := by
    conv_lhs => rw [show x = z+y by unfold z; abel]
    simp only [map_add,inner_add_left,inner_add_right]; ring
  change ⟪x,M x⟫ ≤ ⟪y,M y⟫ + _
  linarith only [ha,hb,hh,h]

end Laughlin.Split
