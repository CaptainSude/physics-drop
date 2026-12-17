import Laughlin.SourceStatement
import OAI.Analysis.LaughlinFock.Model

/-!
# The matrix representation on fermionic occupation space

The two libraries use the same basis indexed by subsets of the orbitals.
We transport matrices to continuous complex-linear endomorphisms, keeping
the order of multiplication, adjoints and the quadratic form.
-/
noncomputable section
namespace Laughlin.Occupied.Link
open Finset Real
open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder
variable {q p : ℕ}
local notation "FMat" => OAI.LaughlinFock.FockMatrix
local notation "Orb" => OAI.LaughlinFock.Orbital

/-- The left action on the Euclidean occupation space. -/
def realize (q : ℕ) : FMat q ≃ₗ[ℂ] End (q+1) :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

theorem realize_apply (A : FMat q) (x : Space (q+1)) :
    realize q A x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  Matrix.toEuclideanLin_apply A x

theorem product (A B : FMat q) :
    realize q (A * B) = realize q A * realize q B := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply, realize_apply, realize_apply, realize_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem adjoint (A : FMat q) :
    realize q Aᴴ = ContinuousLinearMap.adjoint (realize q A) := by
  unfold realize
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]

theorem pos (A : FMat q) (h : A.PosSemidef) (x : Space (q+1)) :
    0 ≤ inner ℝ x (realize q A x) := by
  rw [real_inner, realize_apply, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, dotProduct_comm]
  exact h.re_dotProduct_nonneg x.ofLp

theorem square (A : FMat q) (γ : ℝ) (h : (A * A - γ • A).PosSemidef)
    (x : Space (q+1)) :
    γ * inner ℝ x (realize q A x) ≤ inner ℝ x (realize q A (realize q A x)) := by
  have he := pos _ h x
  rw [map_sub, product, ← Complex.coe_smul, map_smul,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply, Complex.coe_smul, inner_sub_right, real_inner_smul_right] at he
  exact sub_nonneg.mp he

end Laughlin.Occupied.Link
