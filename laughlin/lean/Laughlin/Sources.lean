import Laughlin.StackSquare

/-! # The triangular system for successively lower angular momenta -/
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
variable {k i j l : ℕ} {u D M ε : ℝ} {G : ℕ → Op E} {x y : ℕ → E}

/-- The zero-th coefficient is in the ground space. Each later
coefficient has negative excess angular momentum and is therefore
orthogonal to that space. -/
structure Chain (S : Resolution α H F) (G : ℕ → Op E) (x : ℕ → E) : Prop where
  start : x 0 ∈ F
  unit : ‖x 0‖ = 1
  off : ∀ k, S.P 0 (x (k+1)) = 0
  law : ∀ k, S.generator (x (k+1)) = ∑ j ∈ range (k+1), G (k+1-j) (x j)

theorem lower (hg : 0 < g) (gap : S.band g) (h : S.P 0 w = 0) :
    g * ‖w‖ ≤ ‖S.generator w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← S.squares,← S.squares (S.generator _),mul_sum]
  apply sum_le_sum
  intro i _
  rw [S.generator_project,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  by_cases hi : i = 0
  · simp [hi,h]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le (gap i hi) _) (sq_nonneg _)

def growth (g M : ℝ) (k : ℕ) := 1 + k*M/g

theorem grow (hg : 0 < g) (hM : 0 ≤ M) (k) : 1 ≤ growth g M k :=
  le_add_of_nonneg_right (by positivity)

theorem Chain.bound (h : Chain S G x) (hg : 0 < g) (gap : S.band g) (hM : 0 ≤ M)
    (hm : ∀ d, 1 ≤ d → d ≤ k → ‖G d‖ ≤ M) (hi : i ≤ k) :
    ‖x i‖ ≤ growth g M k ^ i := by
  let P := growth g M k
  have hp : 1 ≤ P := grow hg hM k
  have hh := zero_lt_one.trans_le hp
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [h.unit]
    | succ i =>
      apply (mul_le_mul_iff_right₀ hg).mp
      apply (lower hg gap (h.off i)).trans
      rw [h.law]
      apply (norm_sum_le ..).trans
      have he j (hj : j ∈ range (i+1)) : ‖G (i+1-j) (x j)‖ ≤ M * P^i := by
        rw [mem_range] at hj
        apply ((G _).le_opNorm _).trans
        exact mul_le_mul (hm _ (by omega) (by omega)) ((ih _ hj (by omega)).trans
          (pow_le_pow_right₀ hp (by omega))) (norm_nonneg _) hM
      apply (sum_le_sum he).trans
      rw [sum_const,card_range,nsmul_eq_mul,pow_succ',← mul_assoc,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hM).trans
      unfold growth
      rw [mul_add,mul_div_cancel₀ _ hg.ne']
      exact le_add_of_nonneg_left (by positivity)

end Laughlin.Split
