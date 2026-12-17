import Laughlin.BottomInterpolation
import Laughlin.CoefficientAction

/-! # The lowest occupied orbital has polynomial weight -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

open Tracer Polynomial

theorem at_origin (m : ℕ) (z : Config n) :
    (firstSlice m z).coeff m = polarWave (m+3) z := by
  rw [firstSlice,coeff_mul_C,coeff_mul_X_pow',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero,eval_prod,raise_wave]
  simp only [eval_pow,eval_sub,eval_X,eval_C,zero_sub,prod_pow,prod_neg,card_univ,Fintype.card_fin]
  have h : ((-1:ℂ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination polarWave m z * (∏ i, z i)^3 * (((-1:ℂ)^n)^2+1) * h

theorem below_origin (hj : j < m) (z : Config n) : (firstSlice m z).coeff j = 0 := by
  rw [firstSlice,coeff_mul_C,coeff_mul_X_pow',if_neg (not_le.mpr hj),zero_mul]

variable [IsProbabilityMeasure μ]

theorem removable_bottom (M : Moments μ q) (h : m ≤ q)
    (hi : Integrable (fun z ↦ ‖polarWave (m+3) z‖^2) (configMeasure μ n))
    (i : Fin (n+1)) :
    let f := fun z : Config (n+1) ↦ ‖z i‖^(2*m) * ‖polarWave (m+3) (z ∘ i.succAbove)‖^2
    Integrable f (configMeasure μ (n+1)) ∧
      (∫ z, f z ∂configMeasure μ (n+1)) = (q.choose m : ℝ)⁻¹ * mass μ (m+3) n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) i
  have hp : MeasurePreserving (⇑e) (configMeasure μ (n+1)) (μ.prod (configMeasure μ n)) :=
    measurePreserving_piFinSuccAbove _ _
  let f := fun t : ℂ ↦ ‖t‖^(2*m)
  let g := fun z : Config n ↦ ‖polarWave (m+3) z‖^2
  refine ⟨hp.integrable_comp_of_integrable ((M.finite _ h).mul_prod hi),?_⟩
  exact (hp.integral_comp' (fun p ↦ f p.1 * g p.2)).trans
    ((integral_prod_mul f g).trans (congrArg (· * mass μ (m+3) n) (M.moment _ h)))

theorem inner_mass (M : Moments μ q) (h : 3*n+m ≤ q) :
    mass μ m (n+1) ≤ ((n:ℝ)+1)^5 * (scale q n m ^ 2 * mass μ (m+3) n) := by
  have hi : Integrable (fun z ↦ ‖polarWave (m+3) z‖^2) (configMeasure μ n) := by
    cases n with
    | zero =>
      simp only [polar_eq,Finset.univ_eq_empty,prod_empty]
      exact integrable_const _
    | succ n => exact integrable_wave M (by unfold flux; omega)
  have hh := removable_bottom M (m := m) (by omega) hi
  let f := fun i (z : Config (n+1)) ↦ ‖z i‖^(2*m) * ‖polarWave (m+3) (z ∘ i.succAbove)‖^2
  have hf i (_ : i ∈ univ) : Integrable (f i) (configMeasure μ (n+1)) := (hh i).1
  have hg := (integrable_finset_sum univ hf).const_mul (((n:ℝ)+1)^5)
  have hk := integrable_wave (n := n+1) (m := m) M (by unfold flux; omega)
  apply (integral_mono hk hg (bottom_bound m)).trans_eq
  rw [integral_const_mul,integral_finset_sum _ hf,sum_congr rfl (fun i _ ↦ (hh i).2),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,scale,sq_sqrt (by positivity),
    div_eq_mul_inv,mul_assoc]

end Laughlin.Rim
