import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Compatibility for the OpenAI Laughlin Fock proof on mathlib v4.24

On finite matrices the quadratic form criterion in this mathlib release
is the definition of positive semidefiniteness.
-/

namespace Matrix
variable {n R : Type*} [Fintype n] [Ring R] [PartialOrder R] [StarRing R]
  {M : Matrix n n R}

theorem posSemidef_iff_dotProduct_mulVec :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : n → R, 0 ≤ star x ⬝ᵥ (M *ᵥ x) := Iff.rfl

theorem PosSemidef.of_dotProduct_mulVec_nonneg (h : M.IsHermitian)
    (hx : ∀ x : n → R, 0 ≤ star x ⬝ᵥ (M *ᵥ x)) : M.PosSemidef := ⟨h,hx⟩

theorem PosSemidef.dotProduct_mulVec_nonneg (h : M.PosSemidef) (x : n → R) :
    0 ≤ star x ⬝ᵥ (M *ᵥ x) := h.2 x

theorem posSemidef_sum [AddLeftMono R] {ι : Type*} (s : Finset ι)
    {f : ι → Matrix n n R} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Fintype n] [PartialOrder R] in
theorem IsHermitian.smul {S : Type*} [Star S] [SMul S R] [StarModule S R]
    (h : M.IsHermitian) {c : S} (hc : IsSelfAdjoint c) : (c • M).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, h.eq, (show star c = c from hc)]

omit [Fintype n] [PartialOrder R] in
theorem isHermitian_conjTranspose_mul_self {m : Type*} [Fintype m] (A : Matrix m n R) :
    (Aᴴ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

omit [Fintype n] [PartialOrder R] in
theorem isHermitian_iff_isSymm [TrivialStar R] : M.IsHermitian ↔ M.IsSymm := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rfl
end Matrix
