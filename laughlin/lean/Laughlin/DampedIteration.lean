import Laughlin.DampedStep

/-! # Approximating the displaced filter by contact observables -/
noncomputable section
namespace Laughlin.Droplet
open Rim Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}
variable {V : Op E} {δ D : ℝ} {x y : E} {k : ℕ}

def iterate (U : Flow S) (V : Op E) (hv : 0 < v) (δ : ℝ) (A : Op E) : ℕ → Op E
  | 0 => 0
  | k+1 => pole U hv ((2*v)⁻¹ • (δ • A + update U V v δ * iterate U V hv δ A k))

def cost (v δ D a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2 * (|(2*v)⁻¹| * (|δ| *a + 2*(|2*v-δ| *1 + 2*1*D)*cost v δ D a k))

theorem local_iterate (hV : Tame O p D V) (h : Tame O p a A)
    (hv : 0 < v) (hw : speed C ≤ v) (δ) (k) :
    Tame O p (cost v δ D a k) (iterate U V hv δ A k) := by
  induction k with
  | zero => exact Tame.zero O p
  | succ k ih =>
    have hu := ((Tame.unit O p).scale (2*v-δ)).add ((Tame.rotation O p).mul hV)
    exact broad (((h.scale δ).add (hu.mul ih)).scale _) hv hw

theorem equation (U : Flow S) (V : Op E) (hw : w ∈ F) (hv : 0 < v) (δ A k) :
    step U v (iterate U V hv δ A (k+1) w) =
      δ • A w + update U V v δ (iterate U V hv δ A k w) := by
  rw [iterate,ground_step hw,ContinuousLinearMap.smul_apply,
    smul_inv_smul₀ (show 2*v ≠ 0 by positivity)]
  rfl

namespace Perturb
variable (P : Perturb U V) (hδ : 0 < δ)
include P hδ

theorem contract (hw : w ∈ F) (hv : 0 < v) (h : ‖V‖ ≤ D) (A) (k) :
    ‖iterate U V hv δ A k w - P.filter hδ (A w)‖ ≤ ratio v δ D ^ k * ‖A w‖ := by
  induction k with
  | zero =>
    simpa only [iterate,ContinuousLinearMap.zero_apply,zero_sub,norm_neg,pow_zero,one_mul]
      using (P.sizes hδ (A w)).1
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (show 0 < 2*v by positivity)
    apply (step_lower U v _).trans
    rw [map_sub,Droplet.equation U V hw,P.bridge hδ,add_sub_add_left_eq_sub,← map_sub]
    apply (P.update_bound hv h δ _).trans
    rw [pow_succ',mul_assoc (ratio ..)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by unfold ratio; positivity)) (by positivity)

theorem close (hw : w ∈ F) (hw' : ‖w‖ = 1) (hV : ‖V‖ ≤ D) (hA : ‖A‖ ≤ a)
    (hv : 0 < v) (k) (x) :
    ‖iterate U V hv δ A k w - P.filter hδ x‖ ≤ ratio v δ D ^ k * a + ‖A w - x‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P.filter hδ (A w)) _).trans
  apply add_le_add
  · have hn := A.le_of_opNorm_le hA w
    rw [hw',mul_one] at hn
    exact (P.contract hδ hw hv hV A k).trans
      (mul_le_mul_of_nonneg_left hn (by unfold ratio; positivity))
  rw [← map_sub]
  exact (P.sizes hδ _).1

end Perturb
end Laughlin.Droplet
