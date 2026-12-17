import Laughlin.Leak

/-!
# A divergence test for thin collision tubes

For t = sin²(θ/2), |∇t|² = t(1−t) and Δt = 1−2t. The field
δ ∇t / (t+δ) has a positive divergence on the tube of radius √δ,
up to a constant shift δ. This gives a dimension-free form bound
without Sobolev constants for the electronic space.
-/
noncomputable section
open Real MeasureTheory Set
namespace Laughlin.Motion

def divTest (q q' : ℝ → ℝ) (t f v : ℝ) :=
  ((1-2*t)*q t + t*(1-t)*q' t)*f + q t*v

/-- v is the derivative of f = |χ|² along ∇t. Here g is the sum of
squared magnetic derivatives, so the derivative bound is Cauchy–Schwarz.
The formula is the sphere divergence theorem for q(t) f ∇t. -/
structure RadialTest {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t f g v : X → ℝ) : Prop where
  diff : ∀ x, (v x)^2 ≤ 4*t x*f x*g x
  ibp : ∀ q q' : ℝ → ℝ, (∀ s, 0 ≤ s → HasDerivAt q (q' s) s) → ContinuousOn q' (Ici 0) →
    Integrable (fun x ↦ divTest q q' (t x) (f x) (v x)) μ ∧
      ∫ x, divTest q q' (t x) (f x) (v x) ∂μ = 0

def cutoff (δ t : ℝ) := δ/(t+δ)
def slope (δ t : ℝ) := -δ/(t+δ)^2
def oscillation (δ t f v : ℝ) := 4*divTest (cutoff δ) (slope δ) t f v
def allowance (a δ f g : ℝ) := (a+4*δ)*f + (4*δ/a)*g

variable {δ t a f g v : ℝ}

theorem derivative_cutoff (hd : 0 < δ) (ht : 0 ≤ t) :
    HasDerivAt (cutoff δ) (slope δ t) t := by
  have h := (hasDerivAt_const t δ).div ((hasDerivAt_id t).add_const δ)
    (by change t+δ ≠ 0; positivity)
  simpa [cutoff,slope,Pi.div_def] using h

theorem slope_cont (hd : 0 < δ) : ContinuousOn (slope δ) (Ici 0) := by
  apply ContinuousOn.div continuousOn_const
    (show ContinuousOn (fun t ↦ (t+δ)^2) _ from
      ((continuous_id.add continuous_const).pow 2).continuousOn)
  intro t ht
  exact (pow_pos (add_pos_of_nonneg_of_pos ht hd) _).ne'

theorem absorb (ha : 0 < a) (hd : 0 < δ) (ht : 0 ≤ t)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : v^2 ≤ 4*t*f*g) :
    0 ≤ 4*cutoff δ t*v + a*f + (4*δ/a)*g := by
  have h₁ : (4*cutoff δ t*v)^2 ≤ 16*δ*f*g := by
    rw [mul_pow,cutoff]
    apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (t-δ)) (mul_nonneg hf hg)]
  have h₂ : 16*δ*f*g ≤ (a*f+(4*δ/a)*g)^2 := by
    have h : a*f*((4*δ/a)*g) = 4*δ*f*g := by field_simp
    linarith only [h,sq_nonneg (a*f-(4*δ/a)*g)]
  have h₃ := (sq_le_sq.mp (h₁.trans h₂))
  rw [abs_of_nonneg (by positivity : 0 ≤ a*f+(4*δ/a)*g)] at h₃
  linarith only [(abs_le.mp h₃).1]

theorem bump (ha : 0 < a) (hd : 0 < δ) (ht : 0 ≤ t)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : v^2 ≤ 4*t*f*g) :
    0 ≤ allowance a δ f g + oscillation δ t f v ∧
      (t ≤ δ → f ≤ allowance a δ f g + oscillation δ t f v) := by
  let b := 4*(δ^2*(1+δ))/(t+δ)^2
  have he : allowance a δ f g + oscillation δ t f v =
      b*f + (4*cutoff δ t*v + a*f + (4*δ/a)*g) := by
    unfold allowance oscillation divTest cutoff slope b
    field_simp
    ring
  rw [he]
  have h := absorb ha hd ht hf hg hv
  refine ⟨add_nonneg (mul_nonneg (by unfold b; positivity) hf) h,fun h' ↦ ?_⟩
  have hb : 1 ≤ b := by
    apply (one_le_div₀ (by positivity : 0 < (t+δ)^2)).mpr
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ t+δ) (show t+δ ≤ δ+δ by linarith) 2,
      pow_pos hd 3]
  exact (le_mul_of_one_le_left hf hb).trans (le_add_of_nonneg_right h)

theorem RadialTest.cancel {X : Type*} [MeasurableSpace X] {μ : Measure X} {t f g v}
    (T : RadialTest μ t f g v) (hd : 0 < δ) :
    Integrable (fun x ↦ oscillation δ (t x) (f x) (v x)) μ ∧
      ∫ x, oscillation δ (t x) (f x) (v x) ∂μ = 0 := by
  obtain ⟨h,h'⟩ := T.ibp (cutoff δ) (slope δ) (fun _ ↦ derivative_cutoff hd) (slope_cont hd)
  exact ⟨h.const_mul _,by unfold oscillation; rw [integral_const_mul,h',mul_zero]⟩

end Laughlin.Motion

