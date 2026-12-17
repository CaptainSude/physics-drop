import Laughlin.OperatorPole

/-! # Strict contraction away from the zero eigenspace -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}

def step (U : Flow S) (v : ℝ) : Op E :=
  (2*v) • (1 : Op E) - U.J * hamiltonian S

theorem step_apply (U : Flow S) (v : ℝ) (x) :
    step U v x = (2*v) • x - U.J (S.generator x) := rfl

theorem step_project (U : Flow S) (v : ℝ) (x i) :
    S.P i (step U v x) = (2*v) • S.P i x - S.ω i • U.J (S.P i x) := by
  rw [step_apply,map_sub,map_smul,← U.complex,S.generator_project,map_smul]

theorem step_sq (U : Flow S) (v : ℝ) (x i) :
    ‖S.P i (step U v x)‖^2 = ((2*v)^2 + S.ω i ^ 2)*‖S.P i x‖^2 := by
  have h (y) : ⟪y,U.J y⟫ = 0 := by
    linarith only [U.skew y y,real_inner_comm y (U.J y)]
  rw [step_project,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,h,
    norm_smul,norm_smul,U.norm_J,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem step_lower (U : Flow S) (v : ℝ) (x) : 2*v*‖x‖ ≤ ‖step U v x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← S.squares,← S.squares (step _ _ _),mul_sum]
  apply sum_le_sum
  intro i _
  rw [step_sq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

theorem step_decay (U : Flow S) (hv : 0 < v) (hg : 0 < g) (gap : S.band g)
    {x} (h : S.P 0 x = 0) : 2*v*‖x‖ ≤ Pole.θ v g * ‖step U v x‖ := by
  have hl : √((2*v)^2+g^2) * ‖x‖ ≤ ‖step U v x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,sq_sqrt (by positivity),← S.squares,← S.squares (step _ _ _),mul_sum]
    apply sum_le_sum
    intro i _
    rw [step_sq]
    by_cases hi : i = 0
    · simp [hi,h]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (pow_le_pow_left₀ hg.le (gap i hi) _)) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (Pole.theta_pos hv _).le)
  rw [← mul_assoc,Pole.θ,div_mul_cancel₀ _ (by positivity)]

theorem step_inj (U : Flow S) (hv : 0 < v) : Function.Injective (step U v) := by
  change Function.Injective (step U v).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change step U v x = 0 at hx
  have he := step_lower U v x
  rw [hx,norm_zero] at he
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right he (by positivity))

end Laughlin.Split
