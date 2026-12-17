import Laughlin.SourceCoefficient

/-! # The unpinned operator as a sum of adjoint products -/
noncomputable section
namespace Laughlin.Occupied.Source
open Finset Real
open scoped RealInnerProductSpace
variable {n q i b : ℕ}

/-- The rank-one pair lift in formulas (2.5) and (2.6). -/
def operator (q : ℕ) : End (q+1) :=
  ∑ b ∈ Ico 1 (2*q), ContinuousLinearMap.adjoint (B q b) * B q b

theorem formula (x y : Space (q+1)) :
    ⟪x,operator q y⟫ = ∑ b ∈ Ico 1 (2*q), ⟪row q b x,row q b y⟫ := by
  rw [operator,ContinuousLinearMap.sum_apply,inner_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [B_eq hb,ContinuousLinearMap.mul_apply,real_inner,real_inner,
    ContinuousLinearMap.adjoint_inner_right]

theorem symmetric (x y : Space (q+1)) :
    ⟪x,operator q y⟫ = ⟪operator q x,y⟫ := by
  rw [real_inner_comm y,formula,formula]
  exact sum_congr rfl fun _ _ ↦ real_inner_comm ..

theorem expectation (x : Space (q+1)) : ⟪x,operator q x⟫ = H q x := by
  rw [formula,H]
  exact sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

theorem nonneg (x : Space (q+1)) : 0 ≤ ⟪x,operator q x⟫ := by
  rw [expectation]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem ker (x : Space (q+1)) (h : operator q x = 0) : x ∈ Z q := by
  rw [← zero_energy,← expectation,h,inner_zero_right]

end Laughlin.Occupied.Source
