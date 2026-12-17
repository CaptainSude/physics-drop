import Laughlin.MagneticGap
import Laughlin.Crossover

/-! # Schrödinger return amplitudes at fixed magnetic separation -/
noncomputable section
namespace Laughlin.Microscopic
open Real Chart Transport Filter MeasureTheory Sphere Dynamics Spin Braid Set
open scoped Topology RealInnerProductSpace
variable {n : ℕ} {s K R T t ε ℓ : ℝ} {p v : ℝ → Config 2}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {r : Angle ν}
  {B : Axes μ d r} {C : Affine μ d} {z : Config 2}
open Split

structure Trial (C : Affine μ d) (n : ℕ) (p : ℝ → Config 2) (K R T : ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  A : Dynamics.Motion E
  S : Section A.V A.J n 2
  norm : Chart.Isometry C S
  init : S.framePoint (p 0) = A.w 0
  run : A.Evolution T
  H : Op E
  O : ℂ → Op E
  spin : TensorFields (flux n 2) O
  path : ∀ t, A.H t = H + ∑ i, O (p t i)
  lab : ∀ t ∈ Icc (0:ℝ) 1, Lab C S (p t) K R t

attribute [local instance] Trial.normed Trial.inner Trial.finite

open TensorFields

def cost (K R s : ℝ) := adiabaticError (inverse K R s) (M s) (L s) 1

namespace Trial
variable (Y : Trial C n p K R T)

def amplitude := overlap (Y.A.w 0) (Y.A.J (Y.A.w 0)) (Y.run.u 1)

def reading : Reading C n where
  E := Y.E
  V := Y.A.V
  J := Y.A.J
  S := Y.S
  norm := Y.norm
  skew := Chart.Motion_skew _

theorem start : Y.A.w 0 ∈ Y.A.V := by
  rw [← Y.init]
  exact Y.A.V.smul_mem _ (Y.S.f (p 0)).property

variable (hn : 2 ≤ n) (hs : 0 < s) (hr : radius n s ≤ 1/3)
  (track : Track (radius n s) 1 p v) (small : Small (flux n 2) s p)

include hn hs hr track small in
theorem bounds : Y.A.Bounds (inverse K R s) (M s) (L s) := by
  have h := Y.spin.moving small Y.H Y.path
  exact ⟨fun t ht ↦ (Y.lab t ht).estimate hn hs hr track Y.start,
    fun t _ ↦ (h t).1, fun t _ ↦ (h t).2, inverse_nn ..,
    (norm_nonneg _).trans (h 0).1,(norm_nonneg _).trans (h 0).2⟩

include hn hs hr track small in
theorem estimate [IsProbabilityMeasure μ] (G : Tracer.SphereArea μ d) :
    ‖Y.amplitude - Braid.phase (rotation Y.S p)‖ ≤ cost K R s / T := by
  let F := Chart.periodic Y.S Y.norm G track Y.init
  have hf : ∀ t ∈ Icc (0:ℝ) 1, F.InLine t :=
    fun t ht ↦ aligned (Y.lab t ht).lll (track.distinct t) Y.start
  change ‖Y.amplitude - Braid.phase (Braid.angle F.berry)‖ ≤ _
  rw [← F.holonomy hf,amplitude,overlap_sub,cost,adiabaticError,div_one]
  exact (overlap_le (Y.A.unit 0) ((Y.A.iso _).trans (Y.A.unit 0)) (F.orthogonal _) _).trans
    (Y.run.adiabatic (Y.bounds hn hs hr track small))

end Trial
end Laughlin.Microscopic
