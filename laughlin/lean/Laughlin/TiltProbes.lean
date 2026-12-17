import Laughlin.AffineSpin
import Laughlin.Trajectory

/-! # Constructing the force probes in the rotated chart direction -/
noncomputable section
namespace Laughlin.Chart
open MeasureTheory Sphere Complex
open scoped ComplexConjugate
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def Pointed (B : Axes μ d R) (C : Affine μ d) :=
  ∃ x, ∀ z, represents B x (C.point z) (first z) (z*(first z:ℂ))

def tilt (z v : Config m) (t : ℝ) : Config m := fun i ↦ z i + t*(rotate v i)

@[simp] theorem tilt_zero (z v : Config m) : tilt z v 0 = z := by
  ext i; simp [tilt]

theorem tilt_velocity (z v : Config m) (t : ℝ) : velocity (tilt z v) (rotate v) t := by
  intro i
  simpa only [Complex.ofReal_one,one_mul] using (((hasDerivAt_id' t).ofReal_comp.mul_const (rotate v i)).const_add (z i))

variable {C : Affine μ d} (H : Pointed B C)
include H

theorem Pointed.moving {z : ℝ → ℂ} {v : ℂ} (hv : ∀ t, HasDerivAt z v t) :
    Sphere.moving B (fun t ↦ C.point (z t)) (3*‖v‖) := by
  obtain ⟨a,h⟩ := H
  exact ⟨a,⟨{ u := fun t ↦ first (z t)
              v := fun t ↦ z t*(first (z t):ℂ)
              du := fun t ↦ slope (z t) v
              dv := fun t ↦ v*(first (z t):ℂ)+z t*(slope (z t) v:ℂ)
              point := fun t ↦ h (z t)
              d₁ := fun t ↦ (first_derivative (hv t)).ofReal_comp
              d₂ := fun t ↦ (hv t).mul (first_derivative (hv t)).ofReal_comp
              bound := fun t ↦ coordinate_speed _ _ }⟩⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero m]

theorem Pointed.components {z v : Config m} (M : Marked B n ℓ r (C.point ∘ z) s)
    (hs : ∀ i, 3*‖v i‖ / ℓ ≤ s.B) : Nonempty (Components C M.surface ν z v) := by
  have h (i : Fin m) := M.probes i (fun u ↦ C.point (tilt z v u i)) _
    (H.moving (z := fun u ↦ tilt z v u i) (fun t ↦ tilt_velocity z v t i)) 0
    (by simp)
  choose p w D q h₁ h₂ h₃ h₄ h₅ using h
  refine ⟨tilt z v,tilt_zero z v,tilt_velocity z v 0,p,w,?_,q,D,h₁,h₃,h₄,
    fun i j hij ↦ h₅ i j hij.symm⟩
  intro i
  apply (h₂ i).trans
  rw [rotate,norm_mul,norm_I,one_mul]
  exact hs i

end Laughlin.Chart
