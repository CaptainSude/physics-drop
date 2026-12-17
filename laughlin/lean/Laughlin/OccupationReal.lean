import Laughlin.OccupationCAR

/-! # The real Hilbert structure and the contraction identity -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}

def J (n : ℕ) : Space n →L[ℝ] Space n :=
  (Complex.I • ContinuousLinearMap.id ℂ (Space n)).restrictScalars ℝ

theorem J_apply (x : Space n) : J n x = Complex.I • x := rfl

theorem J_sq (x : Space n) : J n (J n x) = -x := by
  rw [J_apply,J_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem real_inner (x y : Space n) : inner ℝ x y = (inner ℂ x y).re := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
  exact sum_congr rfl fun i _ ↦ real_inner_eq_re_inner ℂ (x i) (y i)

theorem iso (x y : Space n) :
    inner ℝ (J n x) (J n y) = inner ℝ x y := by
  rw [real_inner,real_inner,J_apply,J_apply,inner_smul_left,inner_smul_right,
    ← mul_assoc,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem scalar (c : ℂ) (x : Space n) : c • x = c.re • x + c.im • J n x := by
  apply PiLp.ext
  intro I
  rw [PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply,
    J_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,Complex.real_smul,Complex.real_smul,
    ← mul_assoc,← add_mul,Complex.re_add_im]

theorem adj_real (b : Bool) (u : Fin n → ℂ) (x y : Space n) :
    inner ℝ (field b u x) y = inner ℝ x (field (!b) u y) := by
  rw [real_inner,real_inner,field_adj]

theorem mass (u : Fin n → ℂ) (x : Space n) :
    ‖raise u x‖^2 + ‖lower u x‖^2 = (∑ i, ‖u i‖^2) * ‖x‖^2 := by
  have ht (v : Space n) : inner ℂ v v = (‖v‖:ℂ)^2 := inner_self_eq_norm_sq_to_K v
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_pow,← ht,← ht,
    ← ht,raises,adjoint,← inner_add_right,lower_upper,
    inner_smul_right,dot_square]

end Laughlin.Occupied
