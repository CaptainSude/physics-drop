import Laughlin.RealTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The unitary group from an orthogonal spectral resolution

All operators use the ambient real Hilbert space. Multiplication by
the imaginary unit is denoted by J. In particular the spectral formula
uses real sine and cosine even for a particle-changing observable.
-/
noncomputable section
namespace Laughlin.Transport
open Real Finset
open scoped RealInnerProductSpace

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}

structure Flow (S : Resolution α H F) where
  J : Op E
  square : ∀ x, J (J x) = -x
  unitary : ∀ x y, ⟪J x,J y⟫ = ⟪x,y⟫
  complex : ∀ i x, J (S.P i x) = S.P i (J x)

namespace Flow
variable (U : Flow S)

def R (a : ℝ) : Op E := cos a • (1 : Op E) + sin a • U.J

theorem apply_R (a : ℝ) (x) : U.R a x = cos a • x + sin a • U.J x := rfl

theorem skew (x y) : ⟪U.J x,y⟫ = -⟪x,U.J y⟫ := by
  rw [← U.unitary x (U.J y),U.square,inner_neg_right,neg_neg]

theorem norm_J (x) : ‖U.J x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,U.unitary]

theorem R_adj (a : ℝ) (x y) : ⟪U.R a x,y⟫ = ⟪x,U.R (-a) y⟫ := by
  simp only [apply_R,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,U.skew,cos_neg,sin_neg]; ring

theorem R_proj (a : ℝ) (i : α) (x) : S.P i (U.R a x) = U.R a (S.P i x) := by
  rw [apply_R,map_add,map_smul,map_smul,apply_R,U.complex]

theorem R_group (a b : ℝ) (x) : U.R a (U.R b x) = U.R (a+b) x := by
  simp only [apply_R,map_add,map_smul,U.square,smul_add,smul_smul,cos_add,sin_add,
    add_smul,sub_smul,smul_neg]
  simp only [mul_comm (cos b),mul_comm (sin b)]
  abel

@[simp] theorem R_zero (x) : U.R 0 x = x := by simp [apply_R]

def Q (U : Flow S) (t : ℝ) : Op E :=
  ∑ i, U.R (S.ω i*t) * (S.P i).toContinuousLinearMap

theorem expansion (t : ℝ) (x) : U.Q t x = ∑ i, U.R (S.ω i*t) (S.P i x) := by
  rw [Q,ContinuousLinearMap.sum_apply]
  rfl

theorem project (t : ℝ) (i : α) (x) : S.P i (U.Q t x) = U.R (S.ω i*t) (S.P i x) := by
  rw [U.expansion,map_sum,sum_eq_single i]
  · rw [U.R_proj,S.compose,if_pos rfl]
  · intro j _ hj; rw [U.R_proj,S.compose,if_neg (Ne.symm hj),map_zero]
  · simp

theorem on_piece (t : ℝ) (i : α) (x) : U.Q t (S.P i x) = U.R (S.ω i*t) (S.P i x) := by
  rw [U.expansion,sum_eq_single i]
  · rw [S.compose,if_pos rfl]
  · intro j _ hj; rw [S.compose,if_neg hj,map_zero]
  · simp

theorem adj (t : ℝ) (x y) : ⟪U.Q t x,y⟫ = ⟪x,U.Q (-t) y⟫ := by
  rw [U.expansion,U.expansion,sum_inner,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [U.R_adj,S.sym,U.R_proj,mul_neg]

theorem group (s t : ℝ) (x) : U.Q s (U.Q t x) = U.Q (s+t) x := by
  rw [U.expansion,U.expansion (s+t)]
  simp_rw [U.project,U.R_group,mul_add]

@[simp] theorem initial (x) : U.Q 0 x = x := by simpa [U.expansion] using S.complete x

@[simp] theorem reverse (t : ℝ) (x) : U.Q (-t) (U.Q t x) = x := by rw [U.group,neg_add_cancel,U.initial]

theorem ground (t : ℝ) {w : E} (hw : w ∈ F) : U.Q t w = w := by
  have h : S.P 0 w = w := (S.ground _).trans (Submodule.starProjection_eq_self_iff.mpr hw)
  rw [← h,U.on_piece,S.atZero,zero_mul,U.R_zero]

theorem norm (t : ℝ) (x) : ‖U.Q t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,U.adj,U.reverse,real_inner_self_eq_norm_sq]

theorem J_commutes (t : ℝ) (x) : U.J (U.Q t x) = U.Q t (U.J x) := by
  rw [U.expansion,U.expansion,map_sum]
  simp only [apply_R,map_add,map_smul,U.complex,U.square]

end Flow
end Laughlin.Transport
