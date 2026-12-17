import Laughlin.CutLift
import Laughlin.TurnRotation

/-! # Occupation tables are independent of the ordered basis of allowed orbitals -/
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
open Polynomial
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {S : ℝ} {p : Fin n → ℂ[X]}
  {T : Space n →ₗ[ℝ] RowSpace q n}

def table (hq : 2 ≤ q) (hu : ∀ i, P.U (Fin.castLE h i) = dual q (Axis.orbital q S (p i)))
    (U : Switch n) (hr : ∀ x, ‖T x‖^2 = H q (J h P (U x))) :
    Axis.Table μ q S p T where
  D := rotated (polys q S p) U
  physical x :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hr x).trans
      (energy hq (polynomial B o h P (by omega) hu) (U x)).symm)
  coh := resolved _ (coherent hq (polynomial B o h P (by omega) hu))
  basis := (occupation (polys q S p) U).basis
  norm := (occupation (polys q S p) U).norm
  coeff := coeff
  faithful := faithful
  parseval := squares
  action t x := read (polys q S p) t (U x)

theorem switch (F G : Space n →ₗᵢ[ℝ] Space m) (hs : ∀ x, ∃ y, G y = F x) :
    ∃ U : Switch n, ∀ x, G (U x) = F x := by
  choose f hf using hs
  let L : Space n →ₗᵢ[ℝ] Space n := {
    toFun := f
    map_add' x y := G.injective (by rw [hf,map_add,map_add,hf,hf])
    map_smul' z x := G.injective (by rw [hf,map_smul,map_smul,hf,RingHom.id_apply])
    norm_map' x := by change ‖f x‖ = ‖x‖; rw [← G.norm_map,hf,F.norm_map] }
  exact ⟨LinearIsometry.toLinearIsometryEquiv L rfl,hf⟩

end Laughlin.Occupied.Cut
