import Laughlin.DriveExtend

/-! # Continuity and skew symmetry of the complex Schrödinger generator -/
noncomputable section
namespace Laughlin.Droplet.Drive
open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace ComplexConjugate NNReal
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℝ → E →L[ℂ] E} {w v u : ℝ → E} {T L M b ε a t z : ℝ}

def generator (H : ℝ → E →L[ℂ] E) (T t : ℝ) :=
  - (T • (Complex.I • H t).restrictScalars ℝ)

theorem at_time (t T : ℝ) (x : E) :
    generator H T t x = -(T • (Complex.I • H t x)) := rfl

theorem anti (h : ∀ t x y, ⟪x,H t y⟫ = ⟪H t x,y⟫) (T t : ℝ) (x : E) :
    ⟪x,generator H T t x⟫ = 0 := by
  rw [at_time,inner_neg_right,real_inner_smul_right]
  have he := h t (Complex.I • x) x
  rw [map_smul,skew,real_inner_comm x] at he
  rw [show ⟪x,Complex.I • H t x⟫ = 0 from by linarith only [he],mul_zero,neg_zero]

theorem continuous_generator (hl : 0 ≤ L)
    (h : ∀ a t x y, |⟪x,H a y⟫ - ⟪x,H t y⟫| ≤ L * |t-a| * ‖x‖ * ‖y‖) (T : ℝ) :
    Continuous (generator H T) := by
  have hc : LipschitzWith ⟨L,hl⟩ H := by
    apply LipschitzWith.of_dist_le_mul
    intro a t
    rw [dist_eq_norm,Real.dist_eq,abs_sub_comm]
    change ‖H a - H t‖ ≤ L * |t-a|
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    let x := (H a-H t) y
    by_cases hx : ‖x‖ = 0
    · change ‖x‖ ≤ _
      rw [hx]; positivity
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))
    have he := h a t x y
    rw [← inner_sub_right,← ContinuousLinearMap.sub_apply,real_inner_self_eq_norm_sq,
      abs_of_nonneg (sq_nonneg _),sq] at he
    exact he.trans_eq (by change L * |t-a| * ‖x‖ * ‖y‖ = ‖x‖ * (L * |t-a| * ‖y‖); ring)
  have hu := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).continuous.comp
    (continuous_const.smul hc.continuous : Continuous (fun t ↦ Complex.I • H t))
  exact (continuous_const.smul hu).neg

end Laughlin.Droplet.Drive
