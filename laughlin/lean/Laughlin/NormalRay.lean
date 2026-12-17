import Laughlin.ChordMotion

/-! # The meridian through a flux circle -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

variable {p : ℂ} {a : X} {γ : ℝ → X} {θ v : ℝ → ℝ} {D : ℝ}

def meridianCurve (hp : ‖p‖ = 1) (hg : ∀ t, ray B a p (θ t) (γ t))
    (hv : ∀ t, HasDerivAt θ (v t) t) (hu : ∀ t, |v t| ≤ D) :
    Curve B a γ (2*D) where
  u t := cos (θ t)
  v t := (sin (θ t):ℂ)*p
  du t := (-sin (θ t)*v t:ℝ)
  dv t := ((cos (θ t)*v t:ℝ):ℂ)*p
  point := hg
  d₁ t := (hv t).cos.ofReal_comp
  d₂ t := (hv t).sin.ofReal_comp.mul_const _
  bound t := by
    rw [norm_mul,hp,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (hu _))
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hu _))

def incline (r w t : ℝ) := arcsin r + w*t

theorem incline_diff (r w t) : HasDerivAt (incline r w) w t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul w).const_add (arcsin r))

theorem incline_point (B : Axes μ d R) (a : X) (hr : 0 < r) (hu : r < 1)
    (hp : ‖p‖ = 1) (w : ℝ) : ray B a p (incline r w 0) (B.ring a r p) := by
  have hh := represents.atPoint B a (B.ring a r p)
  rw [h,B.level _ _ hr hu _ hp,B.param _ _ hr hu _ hp] at hh
  rw [ray,incline,mul_zero,add_zero,sin_arcsin (by linarith) hu.le,cos_arcsin]
  exact hh

theorem Full.ray (H : Full B) {x : X} (hp : ‖p‖ = 1) (hx : ray B a p (θ 0) x) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ∀ t, ray B a p (θ t) (γ t) := by
  choose f hf using fun u ↦ H.point a (θ u) hp
  classical
  refine ⟨Function.update f 0 x,Function.update_self ..,fun t ↦ ?_⟩
  by_cases ht : t = 0
  · rw [ht,Function.update_self]; exact hx
  rw [Function.update_of_ne ht]; exact hf _

def normalRay {j : Θ} (hg : ∀ t, ray B a (R.p j) (incline r ℓ t) (γ t)) (hl : 0 < ℓ) :=
  meridianCurve (v := fun _ ↦ ℓ) (R.unit _) hg (incline_diff _ _)
    (fun _ ↦ (abs_of_pos hl).le)

theorem normal_kernel {j : Θ} (hg : ∀ t, ray B a (R.p j) (incline r ℓ t) (γ t))
    (hl : 0 < ℓ) (hr : 0 < r) (hu : r < 1) :
    (normalRay hg hl).q 0 = radial B a r ℓ j := by
  funext x
  rw [radial_eq B a hr hu]
  simp only [Curve.q,Curve.dw,Curve.w,normalRay,meridianCurve,incline,mul_zero,add_zero,
    sin_arcsin (by linarith : -1 ≤ r) hu.le,cos_arcsin,Complex.ofReal_mul,
    Complex.ofReal_neg,height]
  congr 3 <;> ring

end Laughlin.Sphere
