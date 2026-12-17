import Laughlin.BareLine

/-! # Filtering on both droplets with the same operator -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Rim Split Chart
variable {μ : Measure ℂ} {n m q j k N : ℕ} {η : ℝ} {p : X}
  {L : Reach O} (D : FieldEquation O ν) (P : Stack O p μ 0 N)
  (sym : ∀ x y, O.d x y = O.d y x) (hg : 0 < g) (gap : S.band g)
  (hn : 1 ≤ n) (hk : n ≤ N) (hs : 0 < η) (hr : r + η*√n ≤ √n)

variable {w : E}

theorem iterate_tame {f : I → Prop} (h : Tame O f a A) (k : ℕ) :
    Tame O f (2^k * a) ((pole U (envelope O.large).velocity)^[k] A) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.pole

theorem iterate_column (hw : w ∈ F) (U : Flow S) (hv : 0 < v) (A : Op E) (k : ℕ) :
    (pole U hv)^[k] A w = (damp U hv)^[k] (A w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (damp U hv)]
    apply step_inj U hv
    rw [ground_step hw,damp_eq,ih]

theorem damp_ground (U : Flow S) (hv : 0 < v) (x : E) (k : ℕ) :
    S.P 0 ((damp U hv)^[k] x) = S.P 0 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have he := congrArg (S.P 0) (damp_eq U hv ((damp U hv)^[k] x))
    rw [step_project,S.atZero,zero_smul,sub_zero,map_smul,ih] at he
    exact smul_right_injective E (show 2*v ≠ 0 by positivity) he

theorem filtered_lower (U : Flow S) (hv : 0 < v) (x : E) (k : ℕ) :
    ‖F.starProjection x‖^2 ≤ ‖(damp U hv)^[k] x‖^2 := by
  have he := damp_ground U hv x k
  rw [S.ground,S.ground] at he
  rw [← he]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (F.starProjection.le_opNorm _).trans
  exact mul_le_of_le_one_left (norm_nonneg _) F.starProjection_norm_le

theorem filtered_upper (U : Flow S) (hv : 0 < v) (hg : 0 < g) (gap : S.band g)
    {x : E} (hx : S.P 0 x = 0) (hu : ‖x‖ ≤ 2) (k : ℕ) :
    ‖(damp U hv)^[k] x‖^2 ≤ 4 * Pole.θ v g ^ (2*k) := by
  apply (pow_le_pow_left₀ (norm_nonneg _)
    ((damping U hv hg gap hx k).2.trans
      (mul_le_mul_of_nonneg_left hu (pow_nonneg (Pole.theta_pos hv _).le _))) 2).trans_eq
  rw [mul_comm 2 k,pow_mul]; ring

end Laughlin.Bulk

