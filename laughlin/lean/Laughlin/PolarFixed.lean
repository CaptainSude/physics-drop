import Laughlin.PolarDilation

/-! # Homogeneous degree is equivalent to exact support in the occupation basis -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart Cut
variable {p : Config m} 
variable {B} (D₀ : Regular B)
  {w : Space (k+2+1)} {v : Space (k+2+1)}
open Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {r : ℕ}

include o D₀ in
theorem fixed (hw : w ∈ sector _ n) (h : Split.Pure r (evaluation _ n w)) :
    Fixed r w := by
  have he : dilate _ 2 w = (2:ℂ)^r • w := by
    apply faithful o D₀ n (mult_sector _ hw) (charge hw _)
    funext z
    change evaluation _ n (dilate _ 2 w) z = _
    rw [eval_dilate,evaluated_scale,h]
  intro I hi
  have ht := congrArg (fun x : Space (k+2+1) ↦ x I) he
  change (2:ℂ)^total I * w I = (2:ℂ)^r * w I at ht
  have hn : (2:ℂ)^total I ≠ (2:ℂ)^r := by
    intro ha
    have hi' : (2:ℕ)^total I = (2:ℕ)^r := by exact_mod_cast ha
    exact hi ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective hi')
  exact (mul_eq_zero.mp (show ((2:ℂ)^total I - 2^r) * w I = 0 by
    rw [sub_mul,ht,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end Laughlin.Occupied.Polar
