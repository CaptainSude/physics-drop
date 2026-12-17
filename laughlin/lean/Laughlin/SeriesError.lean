import Laughlin.PoleIteration

/-! # The inverse error and its behaviour under complex scalars -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}

theorem residual (U : Flow S) (hv : 0 < v) (hw : w ∈ F) (A : Op E) (z : E) (k : ℕ) :
    2*v*‖series U hv A k w - z + (damp U hv)^[k] z‖ ≤ k * ‖A w - S.generator z‖ := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    apply (step_lower U v _).trans
    rw [iterate_step hw]
    apply (norm_sub_le ..).trans
    rw [norm_smul,norm_of_nonneg (by positivity : 0 ≤ 2*v),U.norm_J,
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

theorem inverse (U : Flow S) (hv : 0 < v) (hg : 0 < g) (gap : S.band g)
    (hz : S.P 0 z = 0) (hw : w ∈ F) (A : Op E) (k : ℕ) :
    ‖series U hv A k w - z‖ ≤ k/(2*v) * ‖A w - S.generator z‖ + Pole.θ v g^k * ‖z‖ := by
  have he := norm_sub_le (series U hv A k w - z + (damp U hv)^[k] z)
    ((damp U hv)^[k] z)
  rw [add_sub_cancel_right] at he
  apply he.trans
  apply add_le_add _ (damping U hv hg gap hz k).2
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact residual U hv hw A z k

theorem j_comm (U : Flow S) : U.J * hamiltonian S = hamiltonian S * U.J := by
  ext x
  simp only [ContinuousLinearMap.mul_apply,ham_apply,Resolution.generator,map_sum,map_smul,U.complex]

theorem shift_left (U : Flow S) (v) (B : Op E) :
    shift U v (U.J * B) = U.J * shift U v B := by
  have hj := j_comm U
  change (2*v) • _ - minus _ _ = U.J * ((2*v) • _ - minus _ _)
  rw [mul_sub,mul_smul_comm]
  congr 1
  unfold minus
  rw [mul_sub,← mul_assoc (U.J * _) U.J, mul_assoc U.J (hamiltonian S),← hj]
  simp only [mul_assoc]

theorem shift_right (U : Flow S) (v) (B : Op E) :
    shift U v (B * U.J) = shift U v B * U.J := by
  have hj := j_comm U
  change (2*v) • _ - minus _ _ = ((2*v) • _ - minus _ _) * U.J
  have he : ((2*v) • B) * U.J = (2*v) • (B * U.J) := by ext; rfl
  rw [sub_mul,he]
  congr 1
  unfold minus
  rw [sub_mul,mul_assoc B U.J, mul_assoc (U.J * _) B, mul_assoc B (U.J * _),
    mul_assoc U.J (hamiltonian S) U.J,← hj]

theorem pole_comm (U : Flow S) (hv : 0 < v) (ha : U.J * A = A * U.J) :
    U.J * pole U hv A = pole U hv A * U.J := by
  apply shift_inj U hv
  rw [shift_left,shift_right,pole_eq,mul_smul_comm,ha]
  ext; rfl

end Laughlin.Split
