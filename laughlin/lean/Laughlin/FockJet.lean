import Laughlin.FockVelocity
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Cubic divisibility from three vanishing Taylor coefficients -/
noncomputable section
namespace Laughlin.Transport.Orbital
open Polynomial
variable {z : ℂ} {P : ℂ[X]}

theorem horizontal (P : ℂ[X]) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ P.eval (z+r)) (P.derivative.eval (z+t)) t :=
  (HasDerivAt.comp_const_add z (t:ℂ) (P.hasDerivAt (z+t))).comp_ofReal

theorem triple (h₀ : P.eval z = 0) (h₁ : P.derivative.eval z = 0)
    (h₂ : P.derivative.derivative.eval z = 0) :
    (X - C z)^3 ∣ P := by
  obtain ⟨A,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot P z from h₀)
  simp only [derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,eval_X,
    eval_C,sub_self,zero_mul,add_zero] at h₁
  obtain ⟨B,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot A z from h₁)
  simp only [derivative_mul,derivative_X_sub_C,one_mul,map_add,eval_add,eval_mul,eval_sub,
    eval_X,eval_C,sub_self,zero_mul,add_zero] at h₂
  have he : B.eval z = 0 := by linear_combination h₂/2
  obtain ⟨D,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot B z from he)
  exact ⟨D,by ring⟩

end Laughlin.Transport.Orbital
