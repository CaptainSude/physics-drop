import Laughlin.UnitOrigin
import Laughlin.RowKernel

/-! # Differentiability of the many-particle action -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}
namespace Columns
variable (P : Columns n)
variable {I L : Occupation n}

def real : Space n ≃ₗᵢ[ℝ] Space n :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := P.Y.toLinearEquiv.toLinearMap.restrictScalars ℝ
      norm_map' := P.Y.norm_map } rfl

theorem real_apply (x : Space n) : P.real x = P.Y x := rfl

variable {t : ℝ} (M : ℝ → Columns n)
  (hm : ∀ i j, DifferentiableAt ℝ (fun u ↦ (M u).U i j) t)
include hm

theorem smooth_state (I : Occupation n) :
    DifferentiableAt ℝ (fun u ↦ (M u).state I) t := by
  induction I using Finset.induction_on_min with
  | h0 => simp_rw [empty]; exact differentiableAt_const _
  | step i I hi ih =>
    simp_rw [fun u ↦ (M u).create hi,raise_apply]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have h := Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp t (hm i j)
    exact h.smul (((put j).restrictScalars ℝ).differentiableAt.comp t ih)

theorem smooth (x : Space n) :
    DifferentiableAt ℝ (fun u ↦ (M u).real x) t := by
  simp_rw [real_apply,Y_apply]
  refine DifferentiableAt.fun_sum fun I _ ↦ ?_
  exact (differentiableAt_const (x I)).smul (smooth_state M hm I)

end Columns
end Laughlin.Occupied
