import Laughlin.Exposure
import Laughlin.SharpExchange

/-!
# A circular experiment at fixed particle number

The evolution solves the Schrödinger equation. Motion packages
the differentiable parallel state and reduced inverse of Kato theory.
The measured quantity uses only the initial state and the evolved state.
There is no locality, screening, derivative bound or phase assumption.
-/
noncomputable section
namespace Laughlin.Transport
open Chart MeasureTheory Sphere Tracer.Plasma Dynamics Braid Real
open scoped RealInnerProductSpace
open Set

structure Experiment (n : ℕ) (z : ℝ → Config 2) (K T : ℝ) where
  E : Type
  X : Type
  Θ : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [measX : MeasurableSpace X]
  [measΘ : MeasurableSpace Θ]
  μ : Measure X
  d : X → X → ℝ
  ν : Measure Θ
  [probX : IsProbabilityMeasure μ]
  [probΘ : IsProbabilityMeasure ν]
  R : Angle ν
  B : Axes μ d R
  C : Affine μ d
  oriented : Pointed B C
  A : Motion E
  S : Section A.V A.J (n+2) 2
  U : Chart.Isometry C S
  initial : S.framePoint (z 0) = A.w 0
  evolution : A.Evolution T
  H : Op E
  O : ℂ → Op E
  spin : Laughlin.Spin.TensorFields (flux (n+2) 2) O
  energy : ∀ t, A.H t = H + ∑ i, O (z t i)
  atTime : ∀ t ∈ Icc (0:ℝ) 1, Fiber B C A S H O (z t) K t

attribute [local instance] Experiment.normed Experiment.inner Experiment.finite
  Experiment.measX Experiment.measΘ Experiment.probX Experiment.probΘ
  Fiber.finA Fiber.finB Fiber.zeroA Fiber.zeroB

namespace Experiment
variable {n : ℕ} {z v : ℝ → Config 2} {K T r b : ℝ}
  (X : Experiment n z K T) (track : Track r b z v)

def amplitude := overlap (X.A.w 0) (X.A.J (X.A.w 0)) (X.evolution.u 1)

include track in
theorem rates (t : ℝ) : ‖X.A.dH t‖ ≤ 64*√(n+2:ℕ) ∧ ‖X.A.ddH t‖ ≤ 3072*(n+2:ℕ) := by
  have hq : flux (n+2) 2 ≤ 4*(n+2) := by unfold flux; omega
  have hh := X.spin.two track.circular X.H
  rw [← funext X.energy] at hh
  have he := hh.speed t
  rw [(X.A.d₁ t).deriv] at he
  have h₁ : (flux (n+2) 2:ℝ) ≤ 4*(n+2:ℕ) := by exact_mod_cast hq
  have h₂ : √(flux (n+2) 2) ≤ 2*√(n+2:ℕ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]; linarith⟩
  exact ⟨by linarith only [he,h₂],
    (X.spin.dynamics track.circular X.H X.energy hq le_rfl t).2⟩

def frame := periodic X.S X.U X.B.area track X.initial

def run (Q : Design 2) (hq : 12*Q.β ≤ clearance r b) (hc : 24*r ≤ Q.C)
    (hu : 3072 ≤ Q.C) (hk : 1 ≤ K) (h : active K Q.a 2 √(n+2:ℕ)) :
    Run (n+2) (scale hk Q.a Q.C 2 √(n+2:ℕ)) z v K (Q.C*√(n+2:ℕ)) (Q.C*(n+2:ℕ)) T where
  E := X.E
  A := X.A
  F := X.frame track
  S := X.evolution
  D t ht := (X.atTime t ht).snapshot (X.frame track) X.U X.oriented track Q hq hc hk h
  sameK _ _ := rfl
  sector t ht := (X.atTime t ht).sector
  state t ht := (X.atTime t ht).state
  istate t ht := (X.atTime t ht).identification
  hamiltonian t ht := (X.atTime t ht).energy (X.energy t)
  positive t ht := (X.atTime t ht).positive (X.energy t)
  section_mem t _ := X.A.V.smul_mem _ (X.S.f (z t)).property
  chart t ht := (X.atTime t ht).chart
  connection t ht := (X.atTime t ht).connection _ X.U X.oriented track Q hq hc hk h
    (periodic_aligned X.U X.B.area track X.initial t)
  speed t _ := (X.rates track t).1.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hu]) (sqrt_nonneg _))
  accel t _ := (X.rates track t).2.trans
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))

end Experiment
end Laughlin.Transport
