import Laughlin.CenteredArc

/-! # A Lipschitz constant for the planar velocity independent of size -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open Braid
variable {C : ChartSpace D s E} {a : ℝ}

theorem speed_delta (s k a t) : ‖speedCoeff s k t - speedCoeff s k a‖ ≤
    2*π^2*|t-a| *|frequency (correction G s) k|^2 := by
  rw [speedCoeff,speedCoeff,← sub_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right (phase_lipschitz ..) (abs_nonneg _)).trans_eq
  rw [← mul_sub,abs_mul,omega,abs_mul,abs_of_pos Real.pi_pos]
  ring

def acceleration (L s) := 2*π^2*budget L s
theorem acceleration_nn (L s) : 0 ≤ acceleration L s :=
  mul_nonneg (by positivity) (budget_nn ..)

namespace ChartSpace
variable (C : ChartSpace D s E)

theorem arc_speed {L} (hc : controlled L (Split.gaussian n)) (hs : 0 < s) (a t) :
    ‖C.speed t - C.speed a‖ ≤ acceleration L s * |t-a| := by
  rw [speed,speed,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  have hu : ∑ k ∈ range (n+1), series L s (cushion s) k ≤ budget L s :=
    (sum_series ..).sum_le_tsum _ (fun _ _ ↦ series_nn ..)
  rw [acceleration,mul_right_comm _ _ |t-a|]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [← sub_smul,norm_smul,piece,norm_smul,Real.norm_of_nonneg (pow_nonneg hs.le _)]
  apply (mul_le_mul_of_nonneg_right (speed_delta ..) (by positivity)).trans
  rw [mul_assoc (2*π^2*|t-a|)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact angular_bound hc C.square hs.le (show |correction G s| ≤ cushion s by
    unfold cushion; linarith) le_rfl k

theorem smooth (h : Visible P D) (hc : controlled P.L (Split.gaussian n)) (hs : 0 < s) (a t) :
    ‖C.tangent t - C.tangent a‖ ≤ acceleration P.L s * |t-a| := by
  rw [tangent,tangent,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (C.root_large h))).trans
    (C.arc_speed hc hs a t)

end ChartSpace
end Laughlin.Droplet
