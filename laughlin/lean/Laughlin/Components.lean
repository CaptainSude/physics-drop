import Laughlin.ConnectionSign

/-!
# Recovering the tangent data from variations of squared chords

The fields here are ordinary unit-direction probes of the same sphere.
Only their values as kernels occur in the input. The log derivative
of the many-electron norm will be a conclusion.
-/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Finset Complex Tracer Tracer.Plasma
open scoped ENNReal

variable {n m : ℕ} {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {s : Scale}
  {G : Surface (volumeN μ n) Θ s m} {C : Affine μ d} {z v : Config m}

structure Components (C : Affine μ d) (G : Surface (volumeN μ n) Θ s m)
    (ν : Measure Θ) (z v : Config m) where
  a : ℝ → Config m
  initial : a 0 = z
  direction : velocity a (rotate v) 0
  p : Fin m → Probe G ν
  speed : Fin m → ℝ
  speed_bound : ∀ i, |speed i| ≤ s.B
  q : Fin m → ℝ → X → ℝ
  D : Fin m → ℝ
  variation : ∀ i, Variation d (fun u ↦ C.point (a u i)) (q i) (D i)
  components : ∀ i x, q i 0 x = speed i * (p i).k x
  center : ∀ i, (p i).c i = 0
  away : ∀ i j, i ≠ j → (p i).c j = (p i).k (C.point (z j))

namespace Components
variable (B : Components C G ν z v)

theorem geometry (hz : Function.Injective z) (i j : Fin m) :
    B.speed i * (B.p i).c j = bare z v i j := by
  by_cases h : i = j
  · simp only [h,B.center,mul_zero,bare,↓reduceIte]
  have hn : B.a 0 i ≠ z j := by rw [B.initial]; exact hz.ne h
  have ht := log_chord (B.direction i) (hasDerivAt_const (0:ℝ) (z j)) hn
  have hd := (B.variation i).diff 0 (C.point (z j))
  simp only [C.dist] at hd
  have hp := (chord_pos hn).ne'
  have he := (hd.log hp).unique ht
  rw [mul_div_cancel_right₀ _ hp,B.initial,B.components] at he
  rw [B.away i j h,bare,if_neg h,he]
  simp [pairLog,metricLog,rotate]

theorem meas (i : Fin m) : Measurable (B.q i 0) := by
  rw [funext (B.components i)]
  exact measurable_const.mul (B.p i).meas

theorem integrable (hn : n ≠ 0) (i : Fin m) : Integrable (B.q i 0) μ := by
  have h0 : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [funext (B.components i)]
  exact ((integrable_smul_measure h0 (ENNReal.natCast_ne_top n)).mp (B.p i).integrable).const_mul _

variable [IsProbabilityMeasure μ] {T : Tests} (P : Gas G T)

theorem force (geo : SphereArea μ d) (hn : n ≠ 0)
    (hρ : Marginal μ d (C.point ∘ z) n P.ρ) :
    HasDerivAt (fun u ↦ Real.log (Z μ d n (C.point ∘ B.a u)))
      (∑ i, B.speed i * (B.p i).field P) 0 := by
  have he : Marginal μ d (C.point ∘ B.a 0) n P.ρ := by rw [B.initial]; exact hρ
  have hd := log_derivative (a := fun u ↦ C.point ∘ B.a u) B.variation geo n 0
    B.meas (B.integrable hn) he
  refine hd.congr_deriv (sum_congr rfl fun i _ ↦ ?_)
  simp_rw [B.components,mul_left_comm (P.ρ _) (B.speed i)]
  rw [integral_const_mul]; rfl

end Components
end Laughlin.Chart
