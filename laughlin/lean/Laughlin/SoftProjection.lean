import Laughlin.BroadenedFilter

/-!
# A bounded approximation to the displaced zero projection

The only input for its construction is that the perturbation is
Hermitian and complex linear. No gap in the smaller droplet is needed.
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

structure Perturb (U : Flow S) (V : Op E) : Prop where
  self : Herm V
  complex : U.J * V = V * U.J

def kernelShift (U : Flow S) (V : Op E) (δ : ℝ) : Op E :=
  δ • (1 : Op E) - U.J * (hamiltonian S + V)

theorem shift_formula (U : Flow S) (V : Op E) (δ) (x) :
    kernelShift U V δ x = δ • x - U.J ((hamiltonian S + V) x) := rfl

namespace Perturb
variable (P : Perturb U V) (hδ : 0 < δ)
include P

theorem hermitian : Herm (hamiltonian S + V) := by
  intro x y
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_left,
    inner_add_right,symmetric S,P.self]

theorem commutes : U.J * (hamiltonian S + V) = (hamiltonian S + V) * U.J := by
  rw [add_mul,mul_add,P.complex,j_comm U]

theorem pythagoras (x : E) (δ) :
    ‖kernelShift U V δ x‖^2 = (δ*‖x‖)^2 + ‖(hamiltonian S + V) x‖^2 := by
  rw [shift_formula,norm_sub_sq_real,real_inner_smul_left,skew_sum U P.self P.complex,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,U.norm_J,mul_pow]
  ring

include hδ

theorem injective : Function.Injective (kernelShift U V δ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change kernelShift U V δ x = 0 at hx
  have he := P.pythagoras x δ
  rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  by_contra hn
  have hp := sq_pos_of_pos (mul_pos hδ (norm_pos_iff.mpr hn))
  linarith only [he,hp,sq_nonneg ‖(hamiltonian S + V) x‖]

def filter (P : Perturb U V) (hδ : 0 < δ) : E →ₗ[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo _ (P.injective hδ)).symm.toLinearMap.comp
    (δ • (LinearMap.id : E →ₗ[ℝ] E))

theorem equation (x : E) : kernelShift U V δ (P.filter hδ x) = δ • x :=
  (LinearEquiv.ofInjectiveEndo _ (P.injective hδ)).apply_symm_apply _

theorem sizes (x) :
    ‖P.filter hδ x‖ ≤ ‖x‖ ∧ ‖(hamiltonian S + V) (P.filter hδ x)‖ ≤ δ*‖x‖ := by
  have he := P.pythagoras (P.filter hδ x) δ
  rw [P.equation hδ,norm_smul,Real.norm_of_nonneg hδ.le] at he
  constructor
  · apply le_of_mul_le_mul_left _ hδ
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm) (by positivity)
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq he.symm) (by positivity)

end Perturb
end Laughlin.Droplet
