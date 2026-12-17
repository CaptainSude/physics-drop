import Laughlin.Crossover

/-!
# Broadening the pole in the contact filter

The speed in the propagation bound is a lower bound on the width
of the filter that can be applied while keeping control of spatial
decay. Larger widths work as well.
-/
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

theorem broad (h : Tame O p a A) (hv : 0 < v) (hw : speed C ≤ v) :
    Tame O p (2*a) (pole U hv A) := by
  refine ⟨(pole_norm ..).trans (mul_le_mul_of_nonneg_left h.norm (by norm_num)),
    pole_comm U hv h.complex,fun d j hj t ↦ ?_⟩
  rw [mul_assoc]
  apply filter_bound hv (mul_nonneg h.nn (Tame.spread_nn O.pos.le d t)) (pole_eq U hv A)
    (minusRight (U.τ t (O.f j)))
  intro s hs
  apply (double_time U A (O.f j) s t).trans
  rw [mul_assoc]
  apply (h.comm d j hj _).trans
  exact mul_le_mul_of_nonneg_left ((Split.triangle O.large d t hs).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hs))
      (Tame.spread_nn O.pos.le d t))) h.nn

theorem symmetric (S : Resolution α H F) : Herm (hamiltonian S) := by
  intro x y
  simp only [ham_apply,Resolution.generator,inner_sum,sum_inner,real_inner_smul_right,
    real_inner_smul_left,S.sym]

theorem skew (U : Flow S) (h : Herm V) (hi : U.J * V = V * U.J) (x y) :
    ⟪x,U.J (V y)⟫ = -⟪U.J (V x),y⟫ := by
  have he : U.J (V x) = V (U.J x) := DFunLike.congr_fun hi x
  rw [he,← h (U.J x),U.skew,neg_neg]

theorem skew_self (U : Flow S) (h : Herm V) (hi : U.J * V = V * U.J) (x) :
    ⟪x,U.J (V x)⟫ = 0 := by
  have he := skew U h hi x x
  rw [real_inner_comm x (U.J (V x))] at he
  linarith only [he]

theorem skew_sum (U : Flow S) (h : Herm V) (hi : U.J * V = V * U.J) (x) :
    ⟪x,U.J ((hamiltonian S + V) x)⟫ = 0 := by
  rw [ContinuousLinearMap.add_apply,map_add,inner_add_right,skew_self U h hi,
    skew_self U (symmetric S) (j_comm U),add_zero]

end Laughlin.Droplet
