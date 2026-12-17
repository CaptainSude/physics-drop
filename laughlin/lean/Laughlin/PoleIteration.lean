import Laughlin.VectorPole

/-!
# Approximating an inverse on all ground columns at once

When Kz = Aw and z is orthogonal to ker K, the iterates recover z
from w. A residual in the equation incurs a controlled additive error.
-/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}

def damp (U : Flow S) (hv : 0 < v) (x : E) :=
  (LinearEquiv.ofInjectiveEndo (step U v).toLinearMap (step_inj U hv)).symm ((2*v) • x)

theorem damp_eq (U : Flow S) (hv : 0 < v) (x) :
    step U v (damp U hv x) = (2*v) • x :=
  (LinearEquiv.ofInjectiveEndo _ (step_inj U hv)).apply_symm_apply _

theorem damping (U : Flow S) (hv : 0 < v) (hg : 0 < g) (gap : S.band g)
    (hz : S.P 0 z = 0) (k : ℕ) :
    S.P 0 ((damp U hv)^[k] z) = 0 ∧ ‖(damp U hv)^[k] z‖ ≤ Pole.θ v g ^ k * ‖z‖ := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let y := (damp U hv)^[k] z
    have hy : S.P 0 (damp U hv y) = 0 := by
      have he := congrArg (S.P 0) (damp_eq U hv y)
      rw [step_project,S.atZero,zero_smul,sub_zero,map_smul,show S.P 0 y = 0 from ih.1,
        smul_zero] at he
      exact (smul_eq_zero.mp he).resolve_left (by positivity)
    refine ⟨hy,?_⟩
    have h := step_decay U hv hg gap hy
    rw [damp_eq,norm_smul,norm_of_nonneg (by positivity : 0 ≤ 2*v),mul_left_comm] at h
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih.2 (Pole.theta_pos hv _).le)
    apply (mul_le_mul_iff_right₀ (show 0 < 2*v by positivity)).mp
    linarith only [h]

def series (U : Flow S) (hv : 0 < v) (A : Op E) : ℕ → Op E
  | 0 => 0
  | k+1 => pole U hv (series U hv A k - (2*v)⁻¹ • (U.J * A))

theorem ground_step (hw : w ∈ F) (U : Flow S) (hv : 0 < v) (A) :
    step U v (pole U hv A w) = (2*v) • A w := by
  have he := DFunLike.congr_fun (pole_eq U hv A) w
  let X := pole U hv A
  change (2*v) • X w - (U.J (S.generator (X w)) - X (U.J (S.generator w))) = _ at he
  rw [S.generator_ground hw,map_zero,map_zero,sub_zero] at he
  exact he

theorem iterate_step (hw : w ∈ F) (U : Flow S) (hv : 0 < v) (A) (z : E) (k : ℕ) :
    step U v (series U hv A (k+1) w - z + (damp U hv)^[k+1] z) =
      (2*v) • (series U hv A k w - z + (damp U hv)^[k] z) -
        U.J (A w - S.generator z) := by
  rw [map_add,map_sub,series,ground_step hw,Function.iterate_succ_apply',damp_eq,
    step_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,smul_sub,smul_inv_smul₀ (by positivity : 2*v ≠ 0),
    map_sub,smul_add,smul_sub]
  abel

end Laughlin.Split
