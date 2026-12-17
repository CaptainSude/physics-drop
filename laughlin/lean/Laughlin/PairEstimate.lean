import Laughlin.SphereFamily

/-!
# Connected two-point correlation for a gas with any number of pins

In particular this includes the unpinned fluid. No separation is
required between an observation and a pin for this estimate.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {K u : ℝ} {A : Fin m → X}
attribute [local instance] Specimen.normed Specimen.inner Specimen.finite
  Specimen.finA Specimen.finB Specimen.zeroA Specimen.zeroB

variable [IsProbabilityMeasure μ]

theorem Specimen.pair_estimate (F : Specimen B A n K) (hk : 1 ≤ K)
    (hu : active K 1 m u) (hA : Apart (fun x y ↦ √(n+2:ℕ)*d x y) u A)
    (hd : u ≤ √(n+2:ℕ)*d y x) :
    |second μ d A n x y - rho μ d A (n+1) x * rho μ d A (n+1) y| ≤
      pref K m * exp (-exponent K 1 m*u) := by
  have he : Apart (fun x y ↦ √(n+2:ℕ)*d x y) (1*u) A := by rwa [one_mul]
  have h := ((F.P.model he).estimate (A := 8) hk hu).decay.pair u _
    (F.body.evaluate.correlation (show 1*u ≤ u by rw [one_mul]) hd)
  have hp : 1 ≤ u := by simpa using hu.1
  rw [← remainder_eq]
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (n := 4) hp)).trans h

theorem Systems.pairs (S : Systems B m) :
    ∃ c C U : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ U ∧
    ∀ᶠ n : ℕ in atTop, ∀ u ≥ U, ∀ A : Fin m → X,
      Apart (fun x y ↦ √(n+2:ℕ)*d x y) u A → ∀ x y, u ≤ √(n+2:ℕ)*d y x →
      |second μ d A n x y - rho μ d A (n+1) x * rho μ d A (n+1) y| ≤
        C * exp (-c*u) := by
  obtain ⟨K,hk,h⟩ := S.uniform
  obtain ⟨U,hU⟩ := eventually_atTop.mp (activation hk zero_lt_one m)
  refine ⟨exponent K 1 m,pref K m,max 1 U,exponent_positive hk zero_lt_one _,
    pref_positive hk _,le_max_left ..,?_⟩
  filter_upwards [h] with n hn
  intro u hu A hA x y hd
  have hs : ∀ i j, i ≠ j → 0 < d (A i) (A j) := fun i j hij ↦
    pos_of_mul_pos_right (lt_of_lt_of_le (zero_lt_one.trans_le
      ((le_max_left ..).trans hu)) (hA i j hij)) (sqrt_nonneg _)
  obtain ⟨F⟩ := hn A hs
  exact F.pair_estimate hk (hU _ ((le_max_right ..).trans hu)) hA hd

end Laughlin.Transport
