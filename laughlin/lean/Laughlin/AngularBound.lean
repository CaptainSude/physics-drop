import Laughlin.AngularStep

/-! # Backward projection along a radial segment -/
noncomputable section
namespace Laughlin.Split
open Transport Set Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Op E} {V W : Submodule ℝ E}
  {F : ℝ → Submodule ℝ E} {L R s t d : ℝ} {x y : E}

structure RadialControl (V : Submodule ℝ E) (F : ℝ → Submodule ℝ E) (M : Op E)
    (L R : ℝ) : Prop where
  self : Herm M
  nn : 0 ≤ L
  start : ∀ x ∈ V, x ∈ F 0 → ⟪x,M x⟫ ≤ 0
  number : ∀ s ∈ Icc (0:ℝ) R, ∀ x ∈ V, (F s).starProjection x ∈ V
  slide : ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) s, ∀ x ∈ F s,
    defect (F t) x ≤ L*(s-t)*‖x‖
  turn : ∀ s ∈ Icc (0:ℝ) R, ∀ x ∈ F s, defect (F s) (M x) ≤ L*‖x‖

namespace RadialControl
variable (C : RadialControl V F M L R)
include C

theorem grid (hd : 0 ≤ d) (he : ‖M‖*d ≤ 1)
    (k : ℕ) (hk : k*d ≤ R) (hx : x ∈ V) (hf : x ∈ F (k*d)) :
    ⟪x,M x⟫ ≤ 3*L^2*(k*d)*‖x‖^2 := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero] at hf ⊢
    exact C.start x hx hf
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk hf ⊢
    have hu : 0 ≤ (k:ℝ)*d := by positivity
    have hb := (le_add_of_nonneg_right hd).trans hk
    let W := F (k*d)
    have h₁ := C.slide _ ⟨add_nonneg hu hd,hk⟩ _ ⟨hu,le_add_of_nonneg_right hd⟩ x hf
    rw [add_sub_cancel_left] at h₁
    have h₂ := C.turn _ ⟨hu,hb⟩ _ (W.starProjection_apply_mem x)
    have h₃ := ih hb (C.number _ ⟨hu,hb⟩ x hx) (W.starProjection_apply_mem x)
    apply (angular_step C.self C.nn hd he h₁ h₂).trans
    have h₄ := h₃.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (projected W x) 2) (by positivity))
    linarith only [h₄]

theorem bound (hs : s ∈ Icc (0:ℝ) R) (hx : x ∈ V) (hf : x ∈ F s) :
    ⟪x,M x⟫ ≤ 3*L^2*s*‖x‖^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (‖M‖*s)
  have hn : 0 < (k:ℝ) := (mul_nonneg (norm_nonneg _) hs.1).trans_lt hk
  have hd := div_nonneg hs.1 hn.le
  have he : ‖M‖*(s/k) ≤ 1 := by rw [← mul_div_assoc,div_le_one hn]; exact hk.le
  have hm := mul_div_cancel₀ s hn.ne'
  simpa only [hm] using C.grid hd he k (hm.le.trans hs.2) hx (by rwa [hm])

end RadialControl
end Laughlin.Split
