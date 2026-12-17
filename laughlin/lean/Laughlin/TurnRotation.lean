import Laughlin.TurnPhase

/-! # The full rotation input follows from the spinor chart axioms -/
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

theorem rotate (a : X) (t : ℝ) (Q : Rotor t) : Nonempty (Rotation (system B o k) a Q) := by
  obtain ⟨C,hc⟩ := Turn.repole B a o
  let A (u : ℝ) := (Turn.move Q C u).back
  let P (u : ℝ) := (A u).power (k+2)
  refine ⟨{
    Y := fun u ↦ (P u).real
    initial := fun x ↦ (P t).initial ((A t).identity (Turn.start Q C)) x
    smooth := Columns.smooth P (Turn.smooth A (Turn.move_smooth Q C))
    bulk := fun u ↦ Turn.bulk B o k (A u)
    carries := ?_
  }⟩
  intro u x y h
  obtain ⟨c,hn,he⟩ := Turn.pull B a Q C o hc u x y h
  exact Turn.carries B o k (A u) x y c hn he

end Laughlin.Occupied
