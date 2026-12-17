import Laughlin.EntireBound

/-!
# Derivative decay by interpolation

Sample at a distance h comparable to the square root of the size of the
density error. A bound on the second derivative propagates the slope of
this secant back to its starting point.
-/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

theorem secant {h : ℝ} (hu : 0 ≤ u) (hh : 0 < h) (hM : 0 ≤ M)
    (hd : Differentiable ℝ f) (hd' : Differentiable ℝ (deriv f))
    (hb : ∀ t, 0 ≤ t → |deriv (deriv f) t| ≤ M)
    (he : ∀ t, u ≤ t → |f t - 1| ≤ C*h^2) :
    |deriv f u| ≤ (M+2*C)*h := by
  have hh' : u < u+h := lt_add_of_pos_right _ hh
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f (deriv f) hh'
    hd.continuous.continuousOn (fun x _ ↦ (hd x).hasDerivAt)
  rw [add_sub_cancel_left,eq_div_iff hh.ne'] at e
  have h₁ : |deriv f x| ≤ 2*C*h := by
    apply (mul_le_mul_iff_left₀ hh).mp
    rw [← abs_of_pos hh,← abs_mul,e]
    rw [abs_of_pos hh]
    have h₀ := abs_le.mp (he u le_rfl)
    have h₂ := abs_le.mp (he (u+h) hh'.le)
    rw [abs_le]; constructor <;> linarith only [h₀.1,h₀.2,h₂.1,h₂.2]
  have h₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := deriv f) (f' := deriv (deriv f)) (s := Icc u x)
    (fun t _ ↦ (hd' t).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hb _ (hu.trans ht.1))
    (convex_Icc _ _) (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx.1),abs_sub_comm] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (show x-u ≤ h by linarith only [hx.2]) hM)
  rw [add_mul]
  have hle := norm_le_norm_sub_add (deriv f u) (deriv f x)
  simp only [Real.norm_eq_abs] at hle
  exact hle.trans (add_le_add h₃ h₁)

theorem Tail.derivative (H : Tail f 1) (hM : 0 < M) (hd : Differentiable ℝ f)
    (hd' : Differentiable ℝ (deriv f)) (hb : ∀ t, 0 ≤ t → |deriv (deriv f) t| ≤ M) :
    Tail (deriv f) 0 := by
  obtain ⟨c,C,hc,hC,h⟩ := H
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨c/2,M+2*C,half_pos hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 0] with u ht hu
  rw [sub_zero]
  apply secant hu (exp_pos _) hM.le hd hd' hb
  intro t hut
  apply (hT t (ht.trans hut)).trans
  rw [scaleError,sq,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt hut) hc.le]

end Laughlin.Rim
