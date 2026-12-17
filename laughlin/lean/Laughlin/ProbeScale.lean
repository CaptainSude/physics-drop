import Laughlin.Horizontal

/-! # Unit magnetic probes along arbitrary spinor paths -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Tracer.Plasma
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

namespace Curve
variable {D : ℝ} {a : X} {γ : ℝ → X} (F : Curve B a γ D)

theorem speed (t : ℝ) : ‖F.transverse t‖ ≤ D := by
  have h := F.total t
  rw [← Complex.sq_norm,← Complex.sq_norm] at h
  have hu : ‖F.u t‖ ≤ 1 := by nlinarith only [h,sq_nonneg ‖F.v t‖]
  have hv : ‖F.v t‖ ≤ 1 := by nlinarith only [h,sq_nonneg ‖F.u t‖]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,add_comm]
  exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hv)
    (mul_le_of_le_one_left (norm_nonneg _) hu)).trans (F.bound _)

theorem scale (t : ℝ) (hl : 0 < ℓ) :
    ∃ k, Field B ℓ (γ t) k ∧ ∀ x, F.q t x = D/ℓ * k x := by
  obtain ⟨g,hg,he⟩ := F.field_at t
  have hn := hg.le.trans (F.speed t)
  let v : ℂ := g / ((D/ℓ:ℝ):ℂ)
  have hd : 0 ≤ D := (norm_nonneg _).trans hn
  have h₁ : ‖v‖ ≤ ℓ ∧ g = ((D/ℓ:ℝ):ℂ)*v := by
    by_cases hD : D = 0
    · have hz := norm_le_zero_iff.mp (hn.trans hD.le)
      simp only [hz,v,zero_div,norm_zero,mul_zero,and_true]
      exact hl.le
    have hp := div_pos (lt_of_le_of_ne hd (Ne.symm hD)) hl
    refine ⟨?_,(mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')).symm⟩
    rw [show v = _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      div_le_iff₀ hp,mul_div_cancel₀ _ hl.ne']
    exact hn
  refine ⟨kernel B a (γ t) v,⟨a,v,h₁.1,rfl⟩,fun x ↦ ?_⟩
  rw [he,kernel,kernel,h₁.2,mul_assoc,mul_div_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

include F in
theorem continuous (x : X) : Continuous (fun t ↦ d (γ t) x) := by
  have hc : Continuous (fun t ↦ ‖F.w t x‖) := (continuous_iff_continuousAt.mpr
    (fun t ↦ (F.derivative t x).continuousAt)).norm
  exact hc.congr (fun t ↦ ((F.point t).det x).symm)

end Curve

end Laughlin.Sphere
