import Laughlin.Caps

/-!
# The normalization lower bound and the small-diameter tail

We retain the constants. In particular the estimates can be applied to
each member of a family with the same comparison constant.
-/
noncomputable section
open MeasureTheory Real Filter
namespace Laughlin.Tracer

theorem singular_mul {x y : ℝ} (a : ℝ) (hx : 0 < x) (hy : 0 < y) :
    singular a (x*y) = singular a x * singular a y := by
  unfold singular
  rw [log_mul hx.ne' hy.ne', mul_add, exp_add]

namespace Concentration
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {n : ℕ} {L : ℕ → ℝ} {W : ℕ → (Fin (n+1) → X) → ℝ} {A : ℝ}

def scale (n : ℕ) (ℓ : ℝ) := (ℓ^2)^n * singular (degree (n+1)) ℓ

theorem scale_pos (n : ℕ) {ℓ : ℝ} (h : 0 < ℓ) : 0 < scale n ℓ :=
  mul_pos (by positivity) (singular_pos _ _)

theorem scale_eq (n : ℕ) {ℓ : ℝ} (h : 0 < ℓ) :
    scale n ℓ = singular (exponent (n+1)-2) ℓ ^ n := by
  unfold scale singular
  rw [← exp_nat_mul, ← exp_log (show 0 < (ℓ^2)^n by positivity), ← exp_add, log_pow, log_pow]
  unfold exponent degree
  push_cast; ring_nf

def lowerCost (n : ℕ) (A : ℝ) := singular (degree (n+1)) 3 / A

theorem lowerCost_pos (n : ℕ) (h : 1 ≤ A) : 0 < lowerCost n A :=
  div_pos (singular_pos _ _) (zero_lt_one.trans_le h)

variable (G : SphereArea μ d) (H : Magnetic L (matrix d) W A)
include G H

theorem size_ceiling (k : ℕ) (x : Fin (n+1) → X) :
    W k x ≤ A * singular (degree (n+1)) (exp (-L k)) := by
  apply H.ceiling
  intro i j hij
  rw [matrix, if_neg hij]
  exact (G.area _).nn _

theorem ball_lower (k : ℕ) {x : Fin (n+1) → X} (hx : x ∈ rooted d n (exp (-L k))) :
    singular (degree (n+1)) (3*exp (-L k)) / A ≤ W k x := by
  rw [div_le_iff₀ (zero_lt_one.trans_le H.constant), mul_comm (W k x), ← flat_weight]
  refine le_trans (weight_anti ?_) (H.lower k x)
  intro i j
  by_cases hij : i = j
  · simp [hij, flat, soften]
  · rw [flat, if_neg hij, soften, if_neg hij, matrix, if_neg hij]
    exact ⟨add_pos_of_nonneg_of_pos ((G.area _).nn _) (exp_pos _),
      by linarith [G.near hx (exp_pos _).le i j]⟩

variable [IsProbabilityMeasure μ] (hm : ∀ k, Measurable (W k))
include hm

theorem finite (k : ℕ) : Integrable (W k) (configMeasure μ (n+1)) := by
  apply (integrable_const (A * singular (degree (n+1)) (exp (-L k)))).mono'
    (hm k).aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (H.positive k x)]
  exact size_ceiling G H k x

theorem mass_lower (k : ℕ) :
    lowerCost n A * scale n (exp (-L k)) ≤ ∫ x, W k x ∂configMeasure μ (n+1) := by
  have h := finite G H hm k
  have hl := exp_pos (-L k)
  have hl' : exp (-L k) ≤ 1 := exp_le_one_iff.mpr (by linarith [H.start k])
  have hi := setIntegral_mono_on
    ((integrable_const (singular (degree (n+1)) (3*exp (-L k))/A)).integrableOn)
    h.integrableOn (G.meas_rooted n _) (fun _ hx ↦ ball_lower G H k hx)
  rw [setIntegral_const, smul_eq_mul, G.root_volume _ hl hl',
    singular_mul _ (by norm_num) hl] at hi
  refine le_trans ?_ (hi.trans (setIntegral_le_integral h
    (Eventually.of_forall fun x ↦ (H.positive k x).le)))
  unfold lowerCost scale
  exact le_of_eq (by ring)

theorem small_mass (k : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    (∫ x in {x | size d x < b*exp (-L k)}, W k x ∂configMeasure μ (n+1)) ≤
      A * b^(2*n) * scale n (exp (-L k)) := by
  have hl := exp_pos (-L k)
  have hl' : exp (-L k) ≤ 1 := exp_le_one_iff.mpr (by linarith [H.start k])
  have hi := setIntegral_mono_on (finite G H hm k).integrableOn
    ((integrable_const _).integrableOn)
    (measurableSet_lt (G.meas_size n) (measurable_const (a := b*exp (-L k))))
    (fun x _ ↦ size_ceiling G H k x)
  rw [setIntegral_const, smul_eq_mul] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_right
    (G.small_volume n (mul_pos hb hl) ((mul_le_of_le_one_left hl.le hb').trans hl'))
    (mul_nonneg (zero_le_one.trans H.constant) (singular_pos _ _).le)).trans ?_)
  rw [mul_pow, mul_pow, pow_mul]
  unfold scale; exact le_of_eq (by ring)

omit G H hm [IsProbabilityMeasure μ] in
theorem fraction {y z u v s : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hs : 0 < s)
    (hy : y ≤ u*s) (hz : v*s ≤ z) : y/z ≤ u/v := by
  rw [div_le_div_iff₀ ((mul_pos hv hs).trans_le hz) hv]
  refine (mul_le_mul_of_nonneg_right hy hv.le).trans ?_
  rw [mul_right_comm u, mul_assoc]
  exact mul_le_mul_of_nonneg_left hz hu

theorem small_probability (k : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    probability (configMeasure μ (n+1)) (W k) {x | size d x < b*exp (-L k)} ≤
      (A/lowerCost n A) * b^(2*n) := by
  rw [div_mul_eq_mul_div]
  exact fraction (mul_nonneg (zero_le_one.trans H.constant) (by positivity))
    (lowerCost_pos _ H.constant) (scale_pos _ (exp_pos _)) (small_mass G H hm k hb hb')
    (mass_lower G H hm k)

end Concentration
end Laughlin.Tracer

