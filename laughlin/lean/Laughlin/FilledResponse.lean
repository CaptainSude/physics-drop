import Laughlin.FilledTangent

/-! # A linear bound for the regularized tangent -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace
attribute [local instance] Split.Lab.meas Split.Lab.normV Split.Lab.innerV Split.Lab.finV
  Split.Lab.normY Split.Lab.spaceY Split.Lab.normZ Split.Lab.spaceZ
  Split.Lab.normE Split.Lab.innerE Split.Lab.finE Split.Lab.finA
  Split.Lab.zeroA Split.Lab.obs Split.Lab.prob
variable {P : Pool} {x y f g : Vector P} {a b s t δ ε : ℝ} {i : Site P} {n N k j : ℕ}

namespace Site
variable (i : Site P)

theorem filter_perp (hs : 0 < s) (hδ : 0 < δ) :
    (i.Z s).starProjection ((i.shift s).filter hδ (tangent i s)) = 0 := by
  let u := (i.shift s).filter hδ (tangent i s)
  let y := (i.Z s).starProjection u
  have hy : y ∈ i.Z s := (i.Z s).starProjection_apply_mem u
  have ho : ⟪y,tangent i s⟫ = 0 := by
    conv_lhs =>
      lhs; rw [← Submodule.starProjection_eq_self_iff.mpr hy]
    rw [Submodule.inner_starProjection_left_eq_right,i.perpendicular hs,inner_zero_right]
  have hk : ⟪y,i.lab.U.J (i.K s u)⟫ = 0 := by
    have he := skew i.lab.U (i.shift s).hermitian (i.shift s).commutes y u
    change _ = -⟪i.lab.U.J (i.K s y),u⟫ at he
    rw [i.null hs.le _ hy,map_zero,inner_zero_left,neg_zero] at he
    exact he
  have he : δ • u - i.lab.U.J (i.K s u) = δ • tangent i s :=
    (i.shift s).equation hδ _
  have hh := congrArg (fun z ↦ ⟪y,z⟫) he
  dsimp only at hh
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hk,ho,mul_zero,sub_zero] at hh
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪y,(i.Z s).starProjection u⟫ = 0
  rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hy]
  exact (mul_eq_zero.mp hh).resolve_left hδ.ne'

theorem full_filter (hs : 0 < s) (hδ : 0 < δ) :
    ‖(i.shift s).filter hδ (tangent i s)‖ ≤
      P.L^2/radiusCost s * (δ*‖tangent i s‖) := by
  let u := (i.shift s).filter hδ (tangent i s)
  have hD := div_nonneg (sq_nonneg P.L) (radius_pos hs).le
  have he := i.coercive hs u
  rw [defect,show (i.Z s).starProjection u = 0 from i.filter_perp hs hδ,sub_zero] at he
  change ‖u‖ ≤ _
  by_cases hz : u = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hD (by positivity)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← sq]
  apply he.trans
  rw [mul_left_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left ((real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    ((i.shift s).sizes hδ _).2 (norm_nonneg _))) hD

end Site

def budget (L s : ℝ) := ∑' k, series L s (cushion s) k
def price (L s : ℝ) := L^2/radiusCost s * budget L s + 1

theorem series_nn (L s b k) : 0 ≤ series L s b k := by unfold series allowance; positivity
theorem budget_nn (L s) : 0 ≤ budget L s := tsum_nonneg (series_nn _ _ _)
theorem price_pos (L) (hs : 0 < s) : 0 < price L s :=
  add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg (sq_nonneg _) (radius_pos hs).le)
    (budget_nn ..)) zero_lt_one

theorem angular_bound_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {L : ℝ} {c : ℕ → ℝ} (h : controlled L c)
    (hu : ∀ k, ‖u k‖^2 = c k) (hs : 0 ≤ s) (ha : |a| ≤ cushion s) (k) :
    ‖angular k u s a‖ ≤ budget L s := by
  have he := angular_tail h hu hs ha (Nat.zero_le k)
  rw [show angular 0 u s a = 0 by simp [angular],zero_sub,norm_neg] at he
  exact he.trans ((sum_series ..).sum_le_tsum _ fun _ _ ↦ series_nn ..)

theorem companion_filter (P : Pool) (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ i in large P, ‖(i.shift s).filter hδ (companion i s)‖ ≤ price P.L s * δ ∧
      ‖companion i s‖ ≤ budget P.L s := by
  filter_upwards [angular_agreement P hs.le hδ hδ,center_le P s] with i hi hc
  refine ⟨?_,angular_bound_all i.base_control i.base_sq hs.le hc _⟩
  have hu : ‖tangent i s‖ ≤ budget P.L s := angular_bound_all i.top_control i.top_sq hs.le hc _
  have h := (i.full_filter hs hδ).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu hδ.le) (div_nonneg (sq_nonneg _) (radius_pos hs).le))
  unfold price
  linarith only [h,(abs_le.mp hi).1]

end Laughlin.Droplet
