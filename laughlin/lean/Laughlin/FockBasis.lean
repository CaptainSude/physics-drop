import Laughlin.WedgeRows
import Laughlin.PairMove

/-!
# Reading the interaction in a single orthonormal orbital basis

The input consists of ordinary Fock coordinates in that basis, the
Clebsch–Gordan row formula and the coherent resolution of the pair
projector. There are no identities relating different orbital bases.
-/
noncomputable section
open Finset Real MeasureTheory Polynomial
namespace Laughlin.Jets.Axis

variable {X E Y : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n q : ℕ} {S : ℝ} {p p' : Fin n → ℂ[X]} {A B : E →ₗ[ℝ] Y}

/-- A record for a *single* orthonormal basis. The weights t apply to
one-particle coordinates. The last equation is the matrix of a
two-body annihilator in the increasing occupation convention. -/
structure Table (μ : Measure X) (q : ℕ) (S : ℝ) (p : Fin n → ℂ[X]) (A : E →ₗ[ℝ] Y) where
  D : (Fin n → ℝ) → E →ₗ[ℝ] Y
  physical : ∀ u, ‖A u‖ = ‖D 1 u‖
  coh : Coherent μ q D
  basis : E ≃ₗ[ℝ] (Occupation n → ℂ)
  norm : ∀ x, ‖x‖^2 = ∑ I, ‖basis x I‖^2
  coeff : Y → Occupation n → Fin (2*q-2+1) → ℂ
  faithful : Function.Injective coeff
  parseval : ∀ y, ‖y‖^2 = ∑ I, rowEnergy (coeff y) I
  action : ∀ t x, coeff (D t x) = remove (matrix q S p) t (basis x)

namespace Table
variable (T : Table μ q S p A)

theorem measured (hS : 0 ≤ S) (hp : ∀ i, (p i).natDegree ≤ q) (t x) :
    ‖T.D t x‖^2 = column q S (amplify t p) (incidences q S (T.basis x)) := by
  rw [T.parseval,T.action,column_remove T.coh.flux hS hp]

theorem measured_one (hS : 0 ≤ S) (hp : ∀ i, (p i).natDegree ≤ q) (x) :
    ‖A x‖^2 = column q S p (incidences q S (T.basis x)) := by
  rw [T.physical,T.measured hS hp]
  rw [show amplify 1 p = p by funext i; simp [amplify]]

def change (U : Table μ q S p' B) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := U.basis.trans T.basis.symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [T.norm,U.norm]
    simp

@[simp] theorem basis_change (U : Table μ q S p' B) (x) :
    T.basis (T.change U x) = U.basis x := T.basis.apply_symm_apply _

def rotated (J : E ≃ₗᵢ[ℝ] E) (t) := (T.D t).comp J.toLinearEquiv.toLinearMap

def occupations (J : E ≃ₗᵢ[ℝ] E) : Occupations n (T.rotated J) where
  r := 2*q-2+1
  basis := J.toLinearEquiv.trans T.basis
  norm x := (congrArg (·^2) (J.norm_map x).symm).trans (T.norm _)
  h := matrix q S p
  coeff := T.coeff
  faithful := T.faithful
  parseval := T.parseval
  matrix t x := T.action t (J x)

def relabel (J : E ≃ₗᵢ[ℝ] E) (s j x) :=
  J.symm.toLinearEquiv.toLinearMap.comp ((T.coh.c s j x).comp J.toLinearEquiv.toLinearMap)

theorem relabel_pair (J : E ≃ₗᵢ[ℝ] E) (s x y) :
    pair (T.relabel J) s x y = J.symm (pair T.coh.c s (J x) y) := by
  simp [pair,relabel]

def coherent (J : E ≃ₗᵢ[ℝ] E) : Coherent μ q (T.rotated J) where
  flux := T.coh.flux
  p := T.coh.p
  nn := T.coh.nn
  bessel := T.coh.bessel
  int := T.coh.int
  schur := T.coh.schur
  c := T.relabel J
  zero j x u := by simp [relabel,T.coh.zero]
  car s t j y x := by
    change ‖J.symm _ - J.symm _‖^2 ≤ _
    rw [← map_sub,J.symm.norm_map]
    exact (T.coh.car s t j y (J x)).trans_eq (by rw [J.norm_map])
  regular s t x := by
    simp only [relabel_pair,← map_sub,J.symm.norm_map]
    exact T.coh.regular s t (J x)
  resolution s t x := by
    simp only [relabel_pair,← map_sub,J.symm.norm_map]
    exact T.coh.resolution s t (J x)

end Table
end Laughlin.Jets.Axis
