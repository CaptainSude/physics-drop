import Laughlin.CutPenalty

/-! # A concrete lift for every orthogonal deletion of fixed rank -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
variable (h : n ≤ q+1) (P : Columns (q+1)) (a : Rows q n)
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def bulkColumn (P : Columns (q+1)) :=
  rotated (CG q (restricted le_rfl P)) P.real.symm

include B o in
theorem bulk (hq : 2 ≤ q) (w : Space (q+1)) :
    ‖bulkColumn P 1 w‖^2 = H q w := by
  obtain ⟨y,rfl⟩ := P.real.surjective w
  change ‖D _ 1 (P.real.symm (P.real y))‖^2 = _
  rw [P.real.symm_apply_apply,energy hq (full B o le_rfl P (by omega)),entire]
  rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : Space n →ₗ[ℝ] Y}

def lift (hq : 2 ≤ q) (hm : q+1-n = m)
    (hr : ∀ x, ‖T x‖^2 = H q (J h P x)) :
    Lift μ m T (Space (q+1)) (RowSpace q (q+1)) where
  n := q+1
  q := q
  D := bulkColumn P
  coherent := resolved _ (coherent hq (full B o le_rfl P (by omega)))
  occ := occupation _ _
  p := mask h
  binary := binary h
  rank := by rw [codim,hm]
  J := inclusion h P
  include_eq := fixed h P _
  onto := fun w ↦ onto h P w _
  restriction x :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hr x).trans (bulk B o P hq _).symm)

variable (hq : 2 ≤ q) (hm : q+1-n = m)
  (hr : ∀ x, ‖T x‖^2 = H q (J h P x))
theorem lifted_energy (w : Space (q+1)) :
    (lift B o h P hq hm hr).jetEnergy w = H q w + cost h P w :=
  congrArg₂ (· + ·) (bulk B o P hq w) (count h P w _)

end Laughlin.Occupied.Cut
