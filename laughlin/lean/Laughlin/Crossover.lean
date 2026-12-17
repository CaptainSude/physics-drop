import Laughlin.CanonicalReading
import Laughlin.ContactExpansion
import Laughlin.NormalizationConstant

/-!
# The elementary exchange crossover

The real angles are in units of π. On the sphere one subtracts the
measured Berry angle of a second loop. On the plane the smooth
magnetic background is subtracted analytically.
-/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
open Tracer Tracer.Plasma
open Transport
variable {γ : ℝ → X}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Coordinates

def sphereExchange (n : ℕ) (s : ℝ) :=
  measured (sectionOf n 2 (allowed_spin _)) (radius n s) 1

def planeExchange (n : ℕ) (s : ℝ) :=
  rotation (sectionOf n 2 (allowed_flat _)) (Braid.exchange (flatRadius s)) / π + s/2

theorem even (z : ℂ) : functionG (-z) = functionG z := by
  unfold functionG
  apply tsum_congr
  intro k
  rw [monomial,monomial,Even.neg_pow (even_two_mul k)]

theorem sphere_angle {L : ℝ} (P : Split.Bounds L) (H : Systems B 2)
    (O : Pointed B C) (hs : 0 < s) :
    Tendsto (fun n ↦ sphereExchange n s) atTop (𝓝 (alpha s)) :=
  curve_reading H O P hs (Eventually.of_forall fun n ↦ ⟨measurement O n,rfl⟩)

theorem plane_angle {L : ℝ} (P : Split.Bounds L) (hs : 0 ≤ s) :
    Tendsto (fun n ↦ planeExchange n s) atTop (𝓝 (alpha s)) :=
  (P.plane.exchange P s).congr fun n ↦ (angle_flat (bargmann n 2) skew hs).symm

theorem phase_limit {y : ℕ → ℝ} {a : ℝ} (h : Tendsto y atTop (𝓝 a)) :
    Tendsto (fun n ↦ Braid.phase (π*y n)) atTop (𝓝 (Braid.phase (π*a))) :=
  (show Continuous (fun t ↦ Braid.phase (π*t)) by unfold Braid.phase; fun_prop).continuousAt.tendsto.comp h

structure Crossover : Prop where
  sphere : NormalLimit (extensions round) functionG
  plane : NormalLimit (extensions gaussian) functionG
  symmetry : ∀ z, functionG (-z) = functionG z
  normalized : G 0 = 1
  positive : ∀ s, 0 < G s
  taylor : ∀ k, iteratedDeriv (2*k) G 0 = common k * (2*k).factorial
  coefficients : ∀ k, 0 ≤ common k
  strict : 0 < common 1
  spherical : ∀ s > 0, Tendsto (fun n ↦ sphereExchange n s) atTop (𝓝 (alpha s))
  planar : ∀ s ≥ 0, Tendsto (fun n ↦ planeExchange n s) atTop (𝓝 (alpha s))
  regular : ∀ s, AnalyticAt ℝ alpha s
  slope : ∀ s > 0, deriv alpha s < 1/2
  fused : alpha 0 = 0
  contact : ∃ A > 0, ∀ s ∈ Set.Icc (0:ℝ) 1, |alpha s - (s/2 - 2*common 1*s^2)| ≤ A*s^4
  far : Tail alpha (1/3)
  normalization : ∃ K > 0, Tail (fun s ↦ G s / leading K s) 1

theorem Family.crossover (F : Split.Family) (D : Regular B) (H : Systems B 2) : Crossover := by
  obtain ⟨L,P⟩ := F.estimates
  obtain ⟨C,O⟩ := pointed D
  have h := plateau P D H
  exact ⟨P.sphere.normal P, P.plane.normal P, even, P.at_zero, P.pos, P.taylor, P.nonnegative,
    P.positive, fun _ ↦ sphere_angle P H O, fun _ ↦ plane_angle P, P.real_analytic,
    fun _ ↦ P.slope, alpha_zero, P.contact, h, P.asymptotic h⟩

end Laughlin.Split
