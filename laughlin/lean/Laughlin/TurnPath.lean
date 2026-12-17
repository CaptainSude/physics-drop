import Laughlin.TurnRotor

/-! # Differentiability of the inverse motion in a fixed spinor chart -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
namespace Turn
variable (A : Turn)
local notation "br" => Transport.Orbital.inner
variable {t : ℝ} (Q : Rotor t)

theorem linear_smooth {g : ℝ → Pair}
    (hg : ∀ b, DifferentiableAt ℝ (fun u ↦ g u b) t) (b : Bool) :
    DifferentiableAt ℝ (fun u ↦ A.f (g u) b) t := by
  simp only [components A (g _),Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((hg _).mul (differentiableAt_const _)).add ((hg _).mul (differentiableAt_const _))

theorem adj_smooth {M : ℝ → Turn}
    (hm : ∀ r b, DifferentiableAt ℝ (fun u ↦ (M u).f r b) t) (r : Pair) (b : Bool) :
    DifferentiableAt ℝ (fun u ↦ (M u).back.f r b) t := by
  have hf (s : Pair) : DifferentiableAt ℝ (fun u ↦ br ((M u).f s) r) t := by
    have he (i : Bool) := Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp t (hm s i)
    exact ((he false).mul (differentiableAt_const _)).add ((he true).mul (differentiableAt_const _))
  cases b
  · exact hf left
  exact hf right

def move (C : Turn) (u : ℝ) := C.back.compose ((rotor Q u).compose C)

theorem move_apply (C : Turn) (u : ℝ) (r : Pair) :
    (move Q C u).f r = C.back.f ((rotor Q u).f (C.f r)) := rfl

theorem move_smooth (C : Turn) (r : Pair) (b : Bool) :
    DifferentiableAt ℝ (fun u ↦ (move Q C u).back.f r b) t := by
  apply adj_smooth (M := move Q C)
  intro r b
  simp only [move_apply]
  apply C.back.linear_smooth
  intro i
  cases i
  · exact (Q.d₁.mul (differentiableAt_const _)).add (Q.d₂.mul (differentiableAt_const _))
  exact (Q.d₃.mul (differentiableAt_const _)).add (Q.d₄.mul (differentiableAt_const _))

theorem start (C : Turn) (r : Pair) : (move Q C t).back.f r = r := by
  have he : (move Q C t).f r = r := by rw [move_apply,rotor_start,back_apply]
  exact (congrArg (move Q C t).back.f he.symm).trans ((move Q C t).back_apply _)

end Turn
end Laughlin.Occupied
