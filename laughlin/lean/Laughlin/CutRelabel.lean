import Laughlin.CutEnergy

/-! # Changing occupation coordinates on an arbitrary set of orbitals -/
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

abbrev Switch (n : ℕ) := Space n ≃ₗᵢ[ℝ] Space n

variable (a : Rows q n) (U : Switch n)

def rotated (t : Fin n → ℝ) := (D a t).comp U.toLinearEquiv.toLinearMap

def occupation : Occupations n (rotated a U) where
  r := 2*q-2+1
  basis := U.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)
  norm x := (congrArg (·^2) (U.norm_map x).symm).trans (norm_sq (U x))
  h := matrix a
  coeff := coeff
  faithful := faithful
  parseval := squares
  matrix t x := read a t (U x)

variable {a} (C : Coherent μ q (D a))
def renamed (s j x) :=
  U.symm.toLinearEquiv.toLinearMap.comp ((C.c s j x).comp U.toLinearEquiv.toLinearMap)

theorem paired (s x y) :
    Jets.pair (renamed U C) s x y = U.symm (Jets.pair C.c s (U x) y) := by
  simp [Jets.pair,renamed]

def resolved : Coherent μ q (rotated a U) where
  flux := C.flux
  p := C.p
  nn := C.nn
  bessel := C.bessel
  int := C.int
  schur := C.schur
  c := renamed U C
  zero j x u := by simp [renamed,C.zero]
  car s t j x u := by
    change ‖U.symm _ - U.symm _‖^2 ≤ _
    rw [← map_sub,U.symm.norm_map]
    exact (C.car s t j x (U u)).trans_eq (by rw [U.norm_map])
  regular s t x := by
    simp only [paired,← map_sub,U.symm.norm_map]
    exact C.regular s t (U x)
  resolution s t x := by
    simp only [paired,← map_sub,U.symm.norm_map]
    exact C.resolution s t (U x)

end Laughlin.Occupied.Cut
