import Laughlin.OperatorBarrier

/-! # The resolvent of the Heisenberg generator -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}

def shift (U : Flow S) (v : ℝ) : Op E →ₗ[ℝ] Op E where
  toFun A := (2*v) • A - drift U A
  map_add' A B := by
    simp only [drift,minus,mul_add,add_mul,smul_add]
    abel
  map_smul' r A := by
    ext x
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,drift,minus,
      ContinuousLinearMap.mul_apply,map_smul,RingHom.id_apply,smul_sub,smul_comm (2*v) r]

theorem shift_eq : shift U v B = (2*v) • A ↔ drift U B = (2*v) • (B-A) := by
  change (2*v) • B - drift U B = _ ↔ _
  rw [smul_sub,sub_eq_iff_eq_add,add_comm,← sub_eq_iff_eq_add,eq_comm]

theorem filter_bound (hv : 0 < v) (ha : 0 ≤ a)
    (h : shift U v B = (2*v) • A)
    (M : Op (Op E)) (he : ∀ t, 0 ≤ t → ‖M (U.τ t A)‖ ≤ a * exp (v*t)) :
    ‖M B‖ ≤ 2*a := by
  have hd (t) : HasDerivAt (fun s ↦ M (U.τ s B))
      ((2*v) • (M (U.τ t B) - M (U.τ t A))) t := by
    refine (M.hasFDerivAt.comp_hasDerivAt t (drift_at U B t)).congr_deriv ?_
    rw [shift_eq.mp h,U.smul,U.sub,map_smul,map_sub]
  simpa only [U.start] using vector_barrier hv ha he hd
    (fun t ↦ (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (U.contraction t B) (norm_nonneg _)))

theorem shift_bound (hv : 0 < v) (h : shift U v B = (2*v) • A) :
    ‖B‖ ≤ 2*‖A‖ :=
  filter_bound hv (norm_nonneg A) h (1 : Op (Op E)) fun t ht ↦
    (U.contraction t A).trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (by positivity)))

theorem shift_inj (U : Flow S) (hv : 0 < v) : Function.Injective (shift U v) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro B h
  have he := shift_bound (A := 0) hv (show shift U v B = _ by rw [h,smul_zero])
  simpa using he

def pole (U : Flow S) (hv : 0 < v) (A : Op E) :=
  (LinearEquiv.ofInjectiveEndo _ (shift_inj U hv)).symm ((2*v) • A)

theorem pole_eq (U : Flow S) (hv : 0 < v) (A : Op E) :
    shift U v (pole U hv A) = (2*v) • A :=
  (LinearEquiv.ofInjectiveEndo _ (shift_inj U hv)).apply_symm_apply _

theorem pole_norm (U : Flow S) (hv : 0 < v) (A : Op E) :
    ‖pole U hv A‖ ≤ 2*‖A‖ := shift_bound hv (pole_eq U hv A)

end Laughlin.Split
