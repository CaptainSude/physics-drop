import Laughlin.SlowDrive

/-! # The mean of a solution on one time interval -/
noncomputable section
namespace Laughlin.Droplet.Drive
open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℝ → E →L[ℂ] E} {w v u : ℝ → E} {T L M b ε a t z : ℝ}

def primitive (u : ℝ → E) (a t : ℝ) := ∫ r in a..t, u r
def average (u : ℝ → E) (a z : ℝ) := (z-a)⁻¹ • primitive u a z

variable (A : Track H w v L M b ε) (S : Solution H w u T)
  (ha : 0 ≤ a) (hz : z ≤ 1) (h : a < z) [CompleteSpace E]

theorem sub (ha : 0 ≤ a) (hz : z ≤ 1) :
    Icc a z ⊆ Icc (0:ℝ) 1 := fun _ ht ↦ ⟨ha.trans ht.1,ht.2.trans hz⟩

theorem derivative (hc : Continuous u) (a t) : HasDerivAt (primitive u a) (u t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter ..) hc.continuousAt

omit [CompleteSpace E] in
theorem recover (h : a < z) (u : ℝ → E) :
    (z-a) • average u a z = primitive u a z := smul_inv_smul₀ (sub_pos.mpr h).ne' _

omit [CompleteSpace E] in
@[simp] theorem primitive_zero (u : ℝ → E) (a) : primitive u a a = 0 := by simp [primitive]

include A S ha hz h

theorem contraction : ‖average u a z‖ ≤ 1 := by
  have he := distance h.le (fun t _ ↦ derivative S.continuous a t)
    (fun t ht ↦ (norm A S (sub ha hz ht)).le)
  rw [primitive_zero,sub_zero,one_mul,← recover h,norm_smul,Real.norm_of_nonneg
    (sub_nonneg.mpr h.le)] at he
  exact le_of_mul_le_mul_left (he.trans_eq (mul_one _).symm) (sub_pos.mpr h)

theorem integrated (y : E) (hy : ‖y‖ ≤ 1) :
    |(⟪Complex.I • y,u z⟫ + T*⟪y,H a (primitive u a z)⟫) - ⟪Complex.I • y,u a⟫| ≤
      T*(L*(z-a))*(z-a) := by
  let f := fun t ↦ ⟪Complex.I • y,u t⟫ + T*⟪y,H a (primitive u a t)⟫
  let g := fun t ↦ T * (⟪y,H a (u t)⟫ - ⟪y,H t (u t)⟫)
  have hd (t) (ht : t ∈ Icc a z) : HasDerivAt f (g t) t := by
    have h₀ := Dynamics.inner_deriv (hasDerivAt_const t (Complex.I • y)) (S.ode _ (sub ha hz ht))
    have h₁ := Dynamics.inner_deriv (hasDerivAt_const t y)
      (((H a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (derivative S.continuous a t))
    have he := h₀.add (h₁.const_mul T)
    simp only [inner_zero_left,add_zero,inner_neg_right,real_inner_smul_right,same,
      Function.comp_apply] at he
    unfold g
    rw [mul_sub,sub_eq_neg_add]
    exact he
  have hb (t) (ht : t ∈ Icc a z) : ‖g t‖ ≤ T*(L*(z-a)) := by
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos S.pos]
    apply mul_le_mul_of_nonneg_left _ S.pos.le
    apply (A.change a t _ _).trans
    rw [norm A S (sub ha hz ht),mul_one,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_of_le_one_right (mul_nonneg A.pos.1 (sub_nonneg.mpr ht.1)) hy).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) A.pos.1)
  have he := distance h.le hd hb
  simpa only [f,Real.norm_eq_abs,primitive_zero,map_zero,inner_zero_right,mul_zero,add_zero] using he

end Laughlin.Droplet.Drive
