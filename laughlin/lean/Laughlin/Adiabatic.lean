import Laughlin.Parallel

/-!
# The finite-time adiabatic estimate

We work directly with the Schrödinger equation and the corrected parallel
state w + i h/T. A scalar maximum argument controls the norm error and
does not require building a time-ordered exponential.
-/

noncomputable section
open scoped RealInnerProductSpace
open Set
namespace Laughlin.Dynamics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An energy estimate for inhomogeneous skew evolution. The factor two
is immaterial. The proof works even through zeros of the error vector. -/
theorem error_estimate {e de : ℝ → E} {R : ℝ} (hn : 0 ≤ R)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt e (de t) t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, |⟪e t,de t⟫| ≤ ‖e t‖ * R) :
    ‖e 1‖ ≤ ‖e 0‖ + 2*R := by
  have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hc : ContinuousOn (fun t ↦ ‖e t‖) (Icc (0:ℝ) 1) :=
    fun t ht ↦ (hd t ht).continuousAt.norm.continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hc
  have hle : ∀ t ∈ Icc (0:ℝ) 1, ‖e t‖ ≤ ‖e x‖ := fun _ ht ↦ hmax ht
  let q := fun t ↦ ⟪e t,e t⟫
  let q' := fun t ↦ ⟪e t,de t⟫ + ⟪de t,e t⟫
  have hdq : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt q (q' t) (Icc 0 1) t :=
    fun t ht ↦ (inner_deriv (hd t ht) (hd t ht)).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0:ℝ) 1, ‖q' t‖ ≤ 2*‖e x‖*R := by
    intro t ht
    rw [Real.norm_eq_abs, show q' t = 2 * ⟪e t,de t⟫ by
      unfold q'; rw [real_inner_comm (e t) (de t), two_mul], abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hr t ht).trans (mul_le_mul_of_nonneg_right (hle t ht) hn)) (by norm_num)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdq hb
    (convex_Icc _ _) h₀ hx
  unfold q at he
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg hx.1] at he
  have hh := (le_abs_self _).trans (he.trans (mul_le_of_le_one_right (by positivity) hx.2))
  refine (hle _ h₁).trans ?_
  by_cases hz : ‖e x‖ = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_left _ ((norm_nonneg (e x)).lt_of_ne (Ne.symm hz))
  nlinarith only [hh, mul_le_mul_of_nonneg_right (hle _ h₀) (norm_nonneg (e 0))]

def adiabaticError (D M L T : ℝ) :=
  (2*D^2*M + 2*(D^2*L + 7*D^3*M^2)) / T

namespace Motion
variable {A : Motion E} {D M L T : ℝ}

/-- Time is scaled to the unit interval. -/
structure Evolution (A : Motion E) (T : ℝ) where
  pos : 0 < T
  u : ℝ → E
  init : u 0 = A.w 0
  schrodinger : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (-(T • A.J (A.H t (u t)))) t

namespace Evolution
variable (S : A.Evolution T)

def err (t : ℝ) := S.u t - A.w t - T⁻¹ • A.J (A.h t)

def slope (t : ℝ) := -(T • A.J (A.H t (S.u t))) - A.dw t - T⁻¹ • A.J (A.dh t)

theorem derivative (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt S.err (S.slope t) t :=
  ((S.schrodinger t ht).sub (A.d₃ t)).sub
    ((A.J.hasFDerivAt.comp_hasDerivAt t (A.d₅ t)).const_smul _)

/-- Exact cancellation of the leading derivative of the ground state. -/
theorem residual (t : ℝ) :
    S.slope t = -(T • A.J (A.H t (S.err t))) - T⁻¹ • A.J (A.dh t) := by
  unfold slope err
  rw [map_sub (A.H t), map_sub (A.H t), A.ground, sub_zero, map_smul, A.comm, A.reduced,
    map_sub, map_smul, A.square, smul_sub, smul_inv_smul₀ S.pos.ne']
  abel

theorem energy (b : A.Bounds D M L) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |⟪S.err t,S.slope t⟫| ≤ ‖S.err t‖ * ((D^2*L + 7*D^3*M^2)/T) := by
  rw [S.residual, inner_sub_right, inner_neg_right, real_inner_smul_right,
    A.skew, mul_zero, neg_zero, zero_sub, abs_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr S.pos), A.iso, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (b.dh ht) S.pos.le) (norm_nonneg _)

/-- A norm bound with all constants given, allowing simultaneous limits in
particle number and time. -/
theorem adiabatic (b : A.Bounds D M L) :
    ‖S.u 1 - A.w 1‖ ≤ adiabaticError D M L T := by
  have hp := S.pos
  have hD := b.gap
  have hL := b.accel
  have he := error_estimate (by positivity) S.derivative (S.energy b)
  have hc : ∀ t ∈ Icc (0:ℝ) 1, ‖T⁻¹ • A.J (A.h t)‖ ≤ D^2*M/T := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), A.iso, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (b.h ht) hp.le
  have h₀ : ‖S.err 0‖ ≤ D^2*M/T := by
    rw [err, S.init, sub_self, zero_sub, norm_neg]
    exact hc _ (left_mem_Icc.mpr zero_le_one)
  calc
    _ ≤ ‖S.err 1‖ + ‖T⁻¹ • A.J (A.h 1)‖ := norm_le_norm_sub_add _ _
    _ ≤ D^2*M/T + 2*((D^2*L + 7*D^3*M^2)/T) + D^2*M/T :=
      add_le_add (he.trans (add_le_add_right h₀ _)) (hc _ (right_mem_Icc.mpr zero_le_one))
    _ = _ := by unfold adiabaticError; ring

end Evolution
end Motion
end Laughlin.Dynamics
