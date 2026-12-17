import Laughlin.DerivativeTail

/-! # Return of the real, unwrapped angle to its plateau -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

theorem beta_tail (hd : Differentiable ℝ f)
    (h : Tendsto f atTop (𝓝 1)) (ht : Tail (deriv f) 0) (q : ℝ) : Tail (beta q f) q := by
  obtain ⟨c,C,hc,hC,h'⟩ := ht
  refine ⟨c/2,2*C*powerCost c 2,half_pos hc,mul_pos (by positivity) (powerCost_pos hc _),?_⟩
  filter_upwards [eventually_gt_atTop 0,h.eventually (lt_mem_nhds
    (by norm_num : (1:ℝ)/2 < 1)),h'] with u hu hf ht
  have hf' : 0 < f u := (by norm_num : (0:ℝ) < 1/2).trans hf
  rw [sub_zero,scaleError] at ht
  rw [beta,if_neg hu.ne',slope_eq (hd u) hf',sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_pos hu,abs_div,abs_of_pos hf']
  have hq : |deriv f u| / (f u) ≤ C*exp (-c*√u)/(1/2) :=
    div_le_div₀ (by positivity) ht (by norm_num) hf.le
  apply (mul_le_mul_of_nonneg_left hq hu.le).trans
  have hh := reserve hc (sqrt_nonneg u) le_rfl 2
  rw [sq_sqrt hu.le] at hh
  rw [scaleError]
  linarith only [mul_le_mul_of_nonneg_left hh hC.le]

variable {m : ℕ} {p : Bool} {g : ℝ}

structure Response (q : ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop
    extends MagneticLimit q F f where
  pos : ∀ u, 0 < u → 0 < f u
  strict : Overshoots q f
  derivative : Tail (deriv f) 0
  plateau : Tail (beta q f) q

theorem Uniform.response (H : Uniform m C g) (L : MagneticLimit q F (curve m p)) :
    Response q F (curve m p) := by
  have hp := fun x hx ↦ H.curve_pos L (u := x) hx
  have ht := L.tails.1.derivative (mul_pos (pos_constant p) (exp_pos 12))
    L.smooth (H.smooth_derivative p) (fun _ ↦ H.second p)
  exact ⟨L,hp,L.ordered hp,ht,beta_tail L.smooth L.sum_rule.1 ht q⟩

end Laughlin.Rim
