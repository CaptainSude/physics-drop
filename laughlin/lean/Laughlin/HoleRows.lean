import Laughlin.HoleGap
import Laughlin.HolePole
import Laughlin.VacantRestriction

/-! # Deriving the vacancy input from the standard bulk gap one flux below -/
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

def rows (g : Gap (k+1)) : Vacancy.Rows (system B o k) o where
  F := (pole B o k).fock
  form v := ((pole B o k).form v).trans (energy B o k v).symm
  adjacent := Hole.adjacent (pole B o k).fock (pole B o k).unit (pole B o k).old_form g

end Laughlin.Occupied
