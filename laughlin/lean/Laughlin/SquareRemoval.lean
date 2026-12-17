import Laughlin.SquareCluster

/-! # The change in squared norm on removing an electron -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}

theorem Tame.compare_of {b c : Op E} {y : E} (ha : Tame O p a A)
    (h : Removal O p d w y r b c)
    (ht : ∀ B, Packet O p d 1 B → ‖S.generator (B w)‖ ≤ 1 * (8*C^2))
    (hd : 0 ≤ d)
    (hg : 0 < g) (gap : S.band g) (hw : w ∈ F) (hu : ‖w‖ = 1) (hv : ‖y‖ = 1) :
    r^2*|‖A y‖^2 - ‖A w‖^2| ≤ stepCost C g d * (2*a*a) := by
  rw [← gram_square,← gram_square]
  have hp : ⟪w,(b*c) w⟫ = r^2 := by
    rw [ContinuousLinearMap.mul_apply,h.adj,h.extract,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    ring
  have hx : ⟪w,b (gram A (c w))⟫ = r^2 * ⟪y,gram A y⟫ := by
    rw [h.adj,h.extract,map_smul,real_inner_smul_left,real_inner_smul_right]; ring
  have hz₀ : Herm (b*c) := by
    intro x y
    rw [ContinuousLinearMap.mul_apply,h.adj,real_inner_comm y ((b*c) x),
      ContinuousLinearMap.mul_apply,h.adj,real_inner_comm (c x)]
  have hz₁ : Packet O p d 1 (b*c) := by simpa only [mul_one] using h.out.product h.inn
  have hy := ha.covariance (ht _ hz₁) hz₁ hw hu hz₀ hd hg gap h.line
  rw [hp] at hy
  have hz := (Flow.matrix_bound w w (minus (gram A) b*c)).trans
    (mul_le_mul_of_nonneg_right (product_bound (ha.square_bound h.out h.inn h.adj) h.inn.norm)
      (by positivity))
  rw [hu,one_mul,mul_one,mul_one,ContinuousLinearMap.mul_apply,
    minus,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_right,hx] at hz
  rw [ContinuousLinearMap.mul_apply] at hy
  rw [abs_sub_comm] at hz
  refine le_trans ?_ ((add_le_add hz hy).trans_eq ?_)
  swap
  · unfold stepCost; change _ = (_ + _ * (16*C^4)) * _
    change _ + _ * (16*C^4 * _) = _
    ring
  rw [← show |r^2 * (⟪y,gram A y⟫-⟪w,gram A w⟫)| = r^2 * |⟪y,gram A y⟫-⟪w,gram A w⟫| by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)],mul_sub,
    mul_comm (r^2) ⟪w,gram A w⟫]
  exact abs_sub_le ..

theorem Tame.compare {b c : Op E} {y : E} (ha : Tame O p a A)
    (h : Removal O p d w y r b c) (T : Interaction O ν) (hd : 0 ≤ d)
    (hg : 0 < g) (gap : S.band g) (hw : w ∈ F) (hu : ‖w‖ = 1) (hv : ‖y‖ = 1) :
    r^2*|‖A y‖^2 - ‖A w‖^2| ≤ stepCost C g d * (2*a*a) :=
  ha.compare_of h (fun _ hp ↦ hp.moment T hw hu) hd hg gap hw hu hv

end Laughlin.Split
