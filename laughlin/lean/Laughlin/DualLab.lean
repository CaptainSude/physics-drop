import Laughlin.DualPenalty
import Laughlin.DualSystem

/-! # The two-hole comparison system at every sufficiently large flux -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
open Transport.Orbital Sphere MeasureTheory
variable {X Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {B : Axes μ d R} {o : X} {s t : ℝ} {c z : ℂ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
open Cut
variable {N : ℕ} {α : Type} [Fintype α] [Zero α]
  {H : Space (q+1) → ℝ} {F : Submodule ℝ (Space (q+1))}
  {S : Resolution α H F} {U : Flow S} {σ : Measure ℂ} [IsProbabilityMeasure σ]
  {C K r : ℝ} {O : Orbitals U (Label X) X C}
  {Y : Type} [MeasurableSpace Y] {ρ : Measure Y}

theorem laboratory (he : q = flux N 2) (hn : 1 ≤ N)
    (M : Jets.Bundle μ d N K r (Cut.length N) (Cut.column B o N 2))
    (hs : ∀ x y, O.d x y = O.d y x)
    (I : Interaction O ρ) (hr : Rim.Radial σ)
    (P : Rim.Stack O o σ 2 N)
    (A : Split.Sectors P (interaction q)) (hv : Split.input P.modes = ann q) :
    Nonempty (Split.Lab N C K r) := by
  subst q
  refine ⟨{
    X := X
    μ := μ
    d := d
    V := Space (flux N 2 - 2 + 1)
    Y := RowSpace (flux N 2) (flux N 2 - 2 + 1)
    Z := RowSpace (flux N 2) (flux N 2 + 1)
    ℓ := Cut.length N
    D := Cut.column B o N 2
    jets := M
    E := Space (flux N 2 + 1)
    α := α
    H := H
    F := F
    S := S
    U := U
    I := Label X
    O := O
    sym := hs
    p := o
    T := Y
    ν := ρ
    interaction := I
    disk := σ
    radial := hr
    layers := P
    B := interaction _
    sectors := A
    matchJet := ?_
  }⟩
  intro s
  rw [hv]
  exact pin_match B o (by unfold flux; omega) (Split.length_pos hn) s

end Laughlin.Occupied.Polar
