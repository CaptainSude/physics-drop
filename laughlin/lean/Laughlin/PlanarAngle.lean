import Laughlin.FlatConnection

/-!
# The planar winding angle in turns

The smooth part of the Berry angle, divided by 2π, is −3u for the
moving triple. At positive radii we take the derivative of the exact
finite-n density. The rotation is constant when u = 0.
-/
noncomputable section
namespace Laughlin.Rim
open Chart Chart.Group MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
variable {n m : ℕ} {y z : ℂ} {u t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}

variable (S : Section V J n (m+3)) (W : FlatNorm S)
  (skew : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)

variable [FiniteDimensional ℝ E]

def flatAngle (u : ℝ) := berry S 0 (√(3*u):ℂ) (2*π) / (2*π) + 3*u

omit [FiniteDimensional ℝ E] in
theorem loop (u : ℝ) : unit S 0 (√(3*u):ℂ) (2*π) = unit S 0 (√(3*u):ℂ) 0 := by
  simp [unit,state,orbit,turn]

omit [FiniteDimensional ℝ E] in
theorem flat_contact : flatAngle S 0 = 0 := by
  have he : unit S 0 0 = fun _ ↦ unit S 0 0 0 := by
    funext t; simp [unit,state,orbit,turn]
  have h (t) : deriv (unit S 0 0) t = 0 := by rw [he]; simp
  simp [flatAngle,berry,Group.connection,h]

include skew in
theorem flat_connection (z w : ℂ) (t : ℝ) :
    Group.connection S z w t = raw S (turn z t) (turn w t) := by
  have hp : 0 < ‖state S z w t‖ := section_ne S _
  have hs : DifferentiableAt ℝ (fun s ↦ ‖state S z w s‖⁻¹) t := ((state_deriv S z w t).differentiableAt.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne'
  have hd := hs.hasDerivAt.fun_smul (state_deriv S z w t)
  have ho : ⟪J (state S z w t),state S z w t⟫ = 0 := by
    have he := skew (state S z w t) (state S z w t)
    rw [real_inner_comm (J (state S z w t))] at he
    linarith only [he]
  unfold Group.connection unit
  rw [hd.deriv,map_smul,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,ho,mul_zero,add_zero]
  unfold state orbit raw Section.connection
  ring

include W skew in
theorem flat_formula (hu : 0 ≤ u) : flatAngle S u = beta m (flatProfile m n) u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,flat_contact,beta_zero]
  have hh (t) : Group.connection S 0 (√(3*u):ℂ) t = beta m (flatProfile m n) u-3*u := by
    rw [flat_connection S skew,show turn 0 t = 0 by simp [turn]]
    exact flat_raw S W skew h (by rw [turn,norm_mul,Braid.phase_norm,one_mul,flat_radius hu])
  rw [flatAngle,berry]
  simp_rw [hh]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

end Laughlin.Rim
