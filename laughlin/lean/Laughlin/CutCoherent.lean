import Laughlin.CutDeterminant

/-! # Pair resolution for full bases and for compressed polynomial families -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)
variable (h : n ≤ q+1) (P : Columns (q+1)) (a : Rows q n)
open Polynomial
def CG (q : ℕ) (u : Fin n → ℕ → ℂ) : Rows q n :=
  fun i j l ↦ Axis.row q (u i) (u j) l.val

def readout (i : Fin (q+1)) (j : ℕ) : ℂ :=
  if hj : j < q+1 then conj (P.U i ⟨j,hj⟩) else 0

def restricted (i : Fin n) := readout P (Fin.castLE h i)

theorem representation (hq : 1 ≤ q) {u : Fin n → ℕ → ℂ}
    (hu : ∀ i, P.U (Fin.castLE h i) = dual q (u i)) :
    Measured B o h P (CG q u) := by
  intro i j x
  rw [hu,hu]
  exact det_row B o _ _ hq x

theorem full (hq : 1 ≤ q) : Measured B o h P (CG q (restricted h P)) := by
  apply representation B o h P hq
  intro i
  funext j
  rw [dual,restricted,readout,dif_pos j.isLt,starRingEnd_self_apply]

def polys (q : ℕ) (S : ℝ) (p : Fin n → ℂ[X]) := CG q fun i ↦ Axis.orbital q S (p i)

theorem polynomial (hq : 1 ≤ q) {S : ℝ} {p : Fin n → ℂ[X]}
    (hu : ∀ i, P.U (Fin.castLE h i) = dual q (Axis.orbital q S (p i))) :
    Measured B o h P (polys q S p) :=
  representation B o h P hq hu

end Laughlin.Occupied.Cut
