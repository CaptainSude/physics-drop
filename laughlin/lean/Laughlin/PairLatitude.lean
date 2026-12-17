import Laughlin.SplitAtlas

/-! # Replacing a symmetric pair by a pole and a point on a fixed meridian -/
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

def polarAngle (t : ℝ) := 4*arctan t
def separation (t : ℝ) := 2*t/(1+t^2)
def area (n : ℕ) (t : ℝ) := 4*(n:ℝ)*t^2

theorem polar_derivative (t) : HasDerivAt polarAngle (4/(1+t^2)) t := by
  apply ((hasDerivAt_arctan t).const_mul 4).congr_deriv
  ring

theorem latitude (t) : sin (polarAngle t/2) = separation t := by
  rw [polarAngle,show 4*arctan t/2 = 2*arctan t by ring,sin_two_mul,
    sin_arctan,cos_arctan,← mul_div_assoc 2 t,div_mul_div_comm,← sq,sq_sqrt (by positivity),
    mul_one,separation]

theorem cotangent (t) : cot (polarAngle t/2) = (1-t^2)/(2*t) := by
  rw [cot_eq_cos_div_sin,latitude,polarAngle,show 4*arctan t/2 = 2*arctan t by ring,
    cos_two_mul',sin_arctan,cos_arctan,div_pow,div_pow,sq_sqrt (by positivity),one_pow,
    ← sub_div,separation,div_div_div_cancel_right₀ (by positivity : (1:ℝ)+t^2 ≠ 0)]

theorem pair_chord (C : Affine μ d) (t : ℝ) :
    d (C.point t) (C.point (-(t:ℂ)))^2 = separation t ^ 2 := by
  rw [C.dist,Chart.chord,sub_neg_eq_add,← Complex.ofReal_add,metric,metric,Complex.normSq_neg,
    Complex.normSq_ofReal,Complex.normSq_ofReal,separation,div_pow]
  ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pair_meridian (h : Meridian B a γ) (C : Affine μ d) (n) (t : ℝ) :
    Z μ d n (C.point ∘ pair t) = Z μ d n ![a,γ (polarAngle t)] := by
  have hh : d a (γ (polarAngle t)) = d (C.point t) (C.point (-(t:ℂ))) := by
    rw [← sq_eq_sq₀ ((B.area.area a).nn _) ((B.area.area _).nn _),pair_chord C,
      h.distance,latitude,sq_abs]
  have e (x y : X) : poles 1 1 x y = ![x,y] := by funext i; fin_cases i <;> rfl
  rw [show C.point ∘ pair t = ![C.point t,C.point (-(t:ℂ))] by funext i; fin_cases i <;> rfl,
    ← e,← e]
  exact Z_poles B n 1 1 hh

end Laughlin.Split
