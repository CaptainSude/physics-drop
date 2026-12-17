import Laughlin.TimeAverage

/-! # Short-time control of the excitation energy and the overlap -/
noncomputable section
namespace Laughlin.Droplet.Drive
open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : ℝ → E →L[ℂ] E} {w v u : ℝ → E} {T L M b ε a t z : ℝ}
variable (A : Track H w v L M b ε) (S : Solution H w u T)
  (ha : 0 ≤ a) (hz : z ≤ 1) (h : a < z) [CompleteSpace E]

def cost (L M b ε T h : ℝ) := ε + b * √(2/(T*h)+L*h) + M*h

include A S ha hz h

theorem energy :
    ⟪average u a z,H a (average u a z)⟫ ≤ 2/(T*(z-a)) + L*(z-a) := by
  have hy := contraction A S ha hz h
  have he := (abs_le.mp (integrated A S ha hz h _ hy)).2
  rw [← recover h,← Complex.coe_smul,map_smul,Complex.coe_smul,real_inner_smul_right] at he
  have hb (x) (hx : x ∈ Icc (0:ℝ) 1) : |⟪Complex.I • average u a z,u x⟫| ≤ 1 := by
    apply (abs_real_inner_le_norm ..).trans
    rw [norm A S hx,mul_one,norm_smul,Complex.norm_I,one_mul]
    exact hy
  have ht := mul_pos S.pos (sub_pos.mpr h)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne']
  linarith only [he,(abs_le.mp (hb a ⟨ha,h.le.trans hz⟩)).2,
    (abs_le.mp (hb z ⟨ha.trans h.le,hz⟩)).1]

theorem linear :
    |(⟪w z,u z⟫ - ⟪v a,primitive u a z⟫) - ⟪w a,u a⟫| ≤ M*(z-a)*(z-a) := by
  let f := fun t ↦ ⟪w t,u t⟫ - ⟪v a,primitive u a t⟫
  let g := fun t ↦ ⟪v t-v a,u t⟫
  have hd (t) (ht : t ∈ Icc a z) : HasDerivAt f (g t) t := by
    have hv : ⟪w t,Complex.I • H t (u t)⟫ = 0 := by
      rw [← map_smul,A.self,A.zero,inner_zero_left]
    have he := (Dynamics.inner_deriv (A.derivative t) (S.ode t (sub ha hz ht))).sub
      (Dynamics.inner_deriv (hasDerivAt_const t (v a)) (derivative S.continuous a t))
    rw [inner_neg_right,real_inner_smul_right,hv,mul_zero,neg_zero,zero_add,inner_zero_left,
      add_zero,← inner_sub_left] at he
    exact he
  have hb (t) (ht : t ∈ Icc a z) : ‖g t‖ ≤ M*(z-a) := by
    unfold g
    apply (norm_inner_le_norm ..).trans
    rw [norm A S (sub ha hz ht),mul_one]
    apply (A.smooth ..).trans
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) A.pos.2.1
  have he := distance h.le hd hb
  simpa only [f,Real.norm_eq_abs,primitive_zero,inner_zero_right,sub_zero] using he

theorem increment :
    |⟪w z,u z⟫ - ⟪w a,u a⟫| ≤ cost L M b ε T (z-a) * (z-a) := by
  have h₁ := A.bound a (average u a z)
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left (contraction A S ha hz h) A.pos.2.2.2)
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (energy A S ha hz h)) A.pos.2.2.1)
  rw [mul_one] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (sub_nonneg.mpr h.le)
  have h₄ := linear A S ha hz h
  rw [← recover h,real_inner_smul_right] at h₄
  unfold cost
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h₄).1,(abs_le.mp h₄).2,h₃,
    mul_le_mul_of_nonneg_left (le_abs_self ⟪v a,average u a z⟫) (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_left (neg_le_abs ⟪v a,average u a z⟫) (sub_nonneg.mpr h.le)])

end Laughlin.Droplet.Drive
