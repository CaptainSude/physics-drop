import Laughlin.ChartLaw
import Laughlin.Concentration

/-!
# The threshold at six under uniform magnetic comparison

The three regimes are diffuse, critical and concentrated.
The six-particle conclusions below are in the original sphere measure.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Laughlin.Tracer

/-- The exact distributional claims in terms of the maximum over all pairs.
L is the logarithm of the reciprocal magnetic length. -/
structure CriticalLaw {S : Type*} [MeasurableSpace S] (ν : Measure S) (δ : S → S → ℝ)
    (L : ℕ → ℝ) (W : ℕ → (Fin 6 → S) → ℝ) : Prop where
  uniform : ∀ z : ℝ, Tendsto (fun n ↦ probability (configMeasure ν 6) (W n)
    {x | -log (size δ x) / L n ≤ z}) atTop (𝓝 (Six.uniformCDF z))
  collapse : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ probability (configMeasure ν 6) (W n)
    {x | ε ≤ size δ x}) atTop (𝓝 0)
  escape : ∀ M : ℝ, Tendsto (fun n ↦ probability (configMeasure ν 6) (W n)
    {x | size δ x / exp (-L n) ≤ M}) atTop (𝓝 0)

open Six

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
  {ν : Measure S} {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ : S → S → ℝ} {d : X → X → ℝ} {a b : X} {C A : ℝ}
  {L : ℕ → ℝ} {W : ℕ → (Fin 6 → S) → ℝ}
  (B : Atlas ν δ μ d a b C)
  (H : Magnetic L (matrix δ) W A) (hm : ∀ k, Measurable (W k))
  (hp : ∀ k, Symmetric (W k)) (hr : ∀ k, Rigid δ (W k))

include B H hm hp hr

theorem critical : CriticalLaw ν δ L W := by
  have h := B.pull_magnetic H
  have hw := B.pull_meas hm
  constructor
  · intro z
    refine (uniform B.disc h B.endpoints hw z).congr' (Eventually.of_forall fun k ↦ ?_)
    exact (B.transport H hm hp hr k (E := {r | -log r / L k ≤ z})
      (measurableSet_le (measurable_id.log.neg.div measurable_const) measurable_const)).symm
  · intro ε hε
    refine (collapse B.disc h B.endpoints hw hε).congr' (Eventually.of_forall fun k ↦ ?_)
    exact (B.transport H hm hp hr k (E := {r | ε ≤ r})
      (measurableSet_le measurable_const measurable_id)).symm
  · intro M
    refine (escape B.disc h B.endpoints hw M).congr' (Eventually.of_forall fun k ↦ ?_)
    exact (B.transport H hm hp hr k (E := {r | r / exp (-L k) ≤ M})
      (measurableSet_le (measurable_id.div measurable_const) measurable_const)).symm

theorem critical_mass :
    0 < (∫ x, shape d a b x ∂configMeasure μ 4) ∧
    Tendsto (fun n ↦ (∫ x, W n x ∂configMeasure ν 6) / L n) atTop
      (𝓝 (10 * ∫ x, shape d a b x ∂configMeasure μ 4)) := by
  refine ⟨B.disc.shape_mass_pos B.endpoints, ?_⟩
  have h := (joint B.disc (B.pull_magnetic H) B.endpoints (B.pull_meas hm)).mass
  rw [window_mass zero_le_one, one_mul] at h
  refine (h.const_mul 10).congr' (Eventually.of_forall fun k ↦ ?_)
  have hs : 0 < L k := by linarith [H.start k]
  dsimp only
  rw [B.integral hs (hm k) (fun x ↦ (H.positive k x).le) (hp k) (hr k)]
  simp only [density, Atlas.pull, Function.comp_apply]
  field_simp

end Laughlin.Tracer

