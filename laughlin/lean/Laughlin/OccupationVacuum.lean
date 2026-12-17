import Laughlin.OccupationParseval

/-! # Realizing the vacuum and the integral number identity -/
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
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem resolution (w : Space (k+2+1)) :
    inner ℝ w (Q _ w) = (↑(k+2:ℕ)+1:ℝ) *
      (∫ x, ‖(system B o k).down x w‖^2 ∂μ) := by
  have he (x : X) :
      (system B o k).down x w = ∑ i, ψ B o (k+2) i x • erase i w := by
    rw [down_apply,lower_apply]
    exact sum_congr rfl fun i _ ↦ by rw [coordinate]
  simp_rw [he]
  rw [parseval,number,mul_inv_cancel_left₀ (by positivity)]

def vac (N : ℕ) : Vacuum (grading B o k N) (k+2) where
  f := vacuum (k+2+1)
  phase _ := rfl
  norm := vacuum_norm
  number := resolution B o k

end Laughlin.Occupied
