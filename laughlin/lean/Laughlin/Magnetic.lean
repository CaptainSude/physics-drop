import Laughlin.CollisionsNull
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weights on the magnetic scale

L = log(1/ℓ), with ℓ the angular magnetic length. Sequences start after
any fixed finite-size threshold. We separate the comparison of weights
from its consequences for probabilities. The comparison is uniform through
collisions, while asymptotic equality is only required off the magnetic scale.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Laughlin.Tracer

variable {Y : Type*} {m : ℕ} {L : ℕ → ℝ} {D : Y → Distances m}
  {W : ℕ → Y → ℝ} {A : ℝ}

def Separated (L : ℕ → ℝ) (D : Y → Distances m) (y : ℕ → Y) :=
  ∀ i j, i ≠ j → Tendsto (fun n ↦ exp (L n) * D (y n) i j) atTop atTop

/-- Uniform comparison lemma, with constants recorded in both directions.
For the critical limit only the upper bound and separation limit are used. -/
structure Magnetic (L : ℕ → ℝ) (D : Y → Distances m) (W : ℕ → Y → ℝ) (A : ℝ) : Prop where
  start : ∀ n, 2 ≤ L n
  grows : Tendsto L atTop atTop
  constant : 1 ≤ A
  upper : ∀ n y, W n y ≤ A * weight (soften (D y) (exp (-(L n))))
  lower : ∀ n y, weight (soften (D y) (exp (-(L n)))) ≤ A * W n y
  away : ∀ y, Separated L D y →
    Tendsto (fun n ↦ W n (y n) / weight (D (y n))) atTop (𝓝 1)

namespace Magnetic
variable (H : Magnetic L D W A)
include H

theorem positive (n) (y) : 0 < W n y := by
  have h := (weight_pos _).trans_le (H.lower n y)
  exact pos_of_mul_pos_right h (by linarith [H.constant])

theorem uncut (n : ℕ) {y : Y} (hp : Positive (D y)) (hu : UnitDiag (D y)) :
    W n y ≤ A * weight (D y) :=
  (H.upper n y).trans (mul_le_mul_of_nonneg_left
    (weight_soft hp hu (exp_pos _).le) (by linarith [H.constant]))

theorem ceiling (n : ℕ) {y : Y} (hd : ∀ i j, i ≠ j → 0 ≤ D y i j) :
    W n y ≤ A * singular (degree m) (exp (-(L n))) :=
  (H.upper n y).trans (mul_le_mul_of_nonneg_left
    (soft_ceiling hd (exp_pos _)) (by linarith [H.constant]))

theorem fixed_limit {y : Y} (hp : Positive (D y)) :
    Tendsto (fun n ↦ W n y) atTop (𝓝 (weight (D y))) := by
  have hs : Separated L D (fun _ ↦ y) := fun i j hij ↦
    (Real.tendsto_exp_atTop.comp H.grows).atTop_mul_const (hp i j hij)
  simpa [(weight_pos (D y)).ne'] using (H.away _ hs).mul_const (weight (D y))

end Magnetic

/-- Probability of an event, computed by integrating its weight. -/
def probability [MeasurableSpace Y] (μ : Measure Y) (w : Y → ℝ) (B : Set Y) :=
  (∫ x in B, w x ∂μ) / (∫ x, w x ∂μ)

/-- Total variation convergence is expressed as L¹ convergence of normalized
densities. -/
def normalized [MeasurableSpace Y] (μ : Measure Y) (w : Y → ℝ) (y : Y) :=
  w y / ∫ z, w z ∂μ

variable [MeasurableSpace Y] {μ : Measure Y} {w : Y → ℝ}

/-- Normalization preserves L¹ convergence when the limiting mass is positive. -/
theorem normalize_limit
    (hW : ∀ n, Integrable (W n) μ) (hw : Integrable w μ)
    (hn : ∀ x, 0 ≤ w x) (hp : 0 < ∫ x, w x ∂μ)
    (mass : Tendsto (fun n ↦ ∫ x, W n x ∂μ) atTop (𝓝 (∫ x, w x ∂μ)))
    (lone : Tendsto (fun n ↦ ∫ x, |W n x - w x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |normalized μ (W n) x - normalized μ w x| ∂μ) atTop (𝓝 0) := by
  let z := ∫ x, w x ∂μ
  let a := fun n ↦ ∫ x, W n x ∂μ
  have h₁ : Tendsto (fun n ↦ (∫ x, |W n x - w x| ∂μ) * |(a n)⁻¹|) atTop (𝓝 0) := by
    simpa using lone.mul ((mass.inv₀ hp.ne').abs)
  have h₂ : Tendsto (fun n ↦ z * |(a n)⁻¹ - z⁻¹|) atTop (𝓝 0) := by
    simpa [a, z] using ((mass.inv₀ hp.ne').sub_const z⁻¹).abs.const_mul z
  apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    _ (show Tendsto _ atTop (𝓝 0) by simpa only [add_zero] using h₁.add h₂)
  intro n
  have h : Integrable (fun x ↦ |W n x - w x| * |(a n)⁻¹|) μ := ((hW n).sub hw).abs.mul_const |(a n)⁻¹|
  have h' := hw.mul_const |(a n)⁻¹ - z⁻¹|
  rw [show z * |(a n)⁻¹ - z⁻¹| = ∫ x, w x * |(a n)⁻¹-z⁻¹| ∂μ by
    rw [integral_mul_const], ← integral_mul_const, ← integral_add h h']
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (h.add h')
  refine Eventually.of_forall fun x ↦ ?_
  change |W n x / a n - w x / z| ≤ |W n x - w x| * |(a n)⁻¹| + w x * |(a n)⁻¹-z⁻¹|
  rw [show W n x / a n - w x / z =
    (W n x - w x)*(a n)⁻¹ + w x * ((a n)⁻¹ - z⁻¹) by ring]
  simpa [abs_mul, abs_of_nonneg (hn x)] using
    abs_add_le ((W n x - w x)*(a n)⁻¹) (w x * ((a n)⁻¹-z⁻¹))

end Laughlin.Tracer
