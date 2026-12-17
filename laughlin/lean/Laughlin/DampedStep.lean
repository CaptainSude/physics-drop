import Laughlin.SoftProjection

/-!
# Contraction after changing the Hamiltonian

The cross term between the scalar displacement and the skew perturbation
is zero. This permits arbitrarily small final widths δ even for a
perturbation much larger than δ.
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

def ratio (v δ D : ℝ) := √((2*v-δ)^2 + D^2) / (2*v)

theorem narrow (hδ : 0 < δ) (u D : ℝ) :
    ∃ v, 0 < v ∧ u ≤ v ∧ ratio v δ D < 1 := by
  let v := |u| + (δ^2+D^2+1)/δ
  have hv : 0 < v := by unfold v; positivity
  refine ⟨v,hv,(le_abs_self _).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [ratio,div_lt_one (by positivity),Real.sqrt_lt' (by positivity)]
  have hh : δ^2+D^2+1 ≤ v*δ := by
    unfold v
    rw [add_mul,div_mul_cancel₀ _ hδ.ne']
    exact le_add_of_nonneg_left (by positivity)
  linarith only [hh,sq_nonneg δ,sq_nonneg D]

def update (U : Flow S) (V : Op E) (v δ : ℝ) : Op E :=
  (2*v-δ) • 1 + U.J*V

namespace Perturb
variable (P : Perturb U V)
include P

theorem update_bound (hv : 0 < v) (h : ‖V‖ ≤ D) (δ) (x) :
    ‖update U V v δ x‖ ≤ 2*v*(ratio v δ D*‖x‖) := by
  rw [← mul_assoc,ratio,mul_div_cancel₀ _ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  change ‖(2*v-δ) • x + U.J (V x)‖^2 ≤ _
  rw [norm_add_sq_real,real_inner_smul_left,skew_self U P.self P.complex,
    norm_smul,Real.norm_eq_abs,U.norm_J,mul_pow,sq_abs,mul_pow,sq_sqrt (by positivity),
    add_mul,mul_zero,mul_zero,add_zero,← mul_pow D]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (V.le_of_opNorm_le h x) _)

theorem bridge (hδ : 0 < δ) (v) (x) :
    step U v (P.filter hδ x) = δ • x + update U V v δ (P.filter hδ x) := by
  have h : δ • P.filter hδ x -
      U.J ((hamiltonian S + V) (P.filter hδ x)) = δ • x := P.equation hδ x
  conv => rhs; lhs; rw [← h]
  simp only [step_apply,update,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    ham_apply,map_add]
  rw [sub_smul]
  abel

end Perturb

end Laughlin.Droplet
