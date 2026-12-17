import Laughlin.SpectralFlow

/-! # The equation of motion for an observable -/
noncomputable section
namespace Laughlin.Transport
open Real Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}

def hamiltonian (S : Resolution α H F) : Op E := S.op.toContinuousLinearMap

theorem ham_apply (x : E) : hamiltonian S x = S.generator x := rfl

namespace Flow
variable (U : Flow S)

theorem first (a t : ℝ) : HasDerivAt (fun r ↦ U.R (a*r)) (a • (U.J * U.R (a*t))) t := by
  have h := (hasDerivAt_id' t).const_mul a
  refine ((h.cos.smul_const (1 : Op E)).add (h.sin.smul_const U.J)).congr_deriv ?_
  ext x
  simp only [R,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_add,map_smul,
    U.square,smul_add,smul_smul,smul_neg,one_mul,mul_comm a]
  simp only [neg_mul,neg_smul]
  abel

theorem diff (t : ℝ) : HasDerivAt U.Q (U.J * U.Q t * hamiltonian S) t := by
  have h := HasDerivAt.fun_sum (u := univ)
    (fun i _ ↦ (U.first (S.ω i) t).mul_const (S.P i).toContinuousLinearMap)
  refine h.congr_deriv ?_
  ext x
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply,ham_apply,
    Resolution.generator,map_sum,map_smul,ContinuousLinearMap.smul_apply,U.on_piece]
  rfl

theorem ham_comm (t : ℝ) : hamiltonian S * U.Q t = U.Q t * hamiltonian S := by
  ext x
  simp only [ContinuousLinearMap.mul_apply,ham_apply,Resolution.generator,map_sum,map_smul,
    U.project,U.on_piece]

theorem i_comm (t : ℝ) : U.J * U.Q t = U.Q t * U.J := by
  ext x; exact U.J_commutes _ _

def τ (t : ℝ) (A : Op E) := U.Q t * A * U.Q (-t)

theorem action (t : ℝ) (A : Op E) (x) : U.τ t A x = U.Q t (A (U.Q (-t) x)) := rfl

theorem start (A : Op E) : U.τ 0 A = A := by
  ext x; simp [U.action]

theorem undo (t : ℝ) : U.Q (-t) * U.Q t = 1 := by ext x; exact U.reverse t x

theorem multiply (t : ℝ) (A B : Op E) :
    U.τ t (A*B) = U.τ t A * U.τ t B := by
  ext x; simp only [U.action,ContinuousLinearMap.mul_apply,U.reverse]

theorem add (t : ℝ) (A B : Op E) : U.τ t (A+B) = U.τ t A + U.τ t B := by
  simp only [τ,mul_add,add_mul]

theorem sub (t : ℝ) (A B : Op E) : U.τ t (A-B) = U.τ t A - U.τ t B := by
  simp only [τ,mul_sub,sub_mul]

theorem smul (t r : ℝ) (A : Op E) : U.τ t (r • A) = r • U.τ t A := by
  ext x; simp only [U.action,ContinuousLinearMap.smul_apply,map_smul]

theorem contraction (t : ℝ) (A : Op E) : ‖U.τ t A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [U.action,U.norm]
  exact (A.le_opNorm _).trans_eq (by rw [U.norm])

theorem commutes {A : Op E} (ha : U.J * A = A * U.J) (t : ℝ) :
    U.J * U.τ t A = U.τ t A * U.J := by
  rw [τ,← mul_assoc,← mul_assoc,U.i_comm,mul_assoc (U.Q t) U.J,ha,
    ← mul_assoc, mul_assoc _ U.J,U.i_comm,← mul_assoc]

theorem evolve {A : Op E} (ha : U.J * A = A * U.J) (t : ℝ) :
    HasDerivAt (fun r ↦ U.τ r A)
      (U.J * U.τ t (hamiltonian S * A - A * hamiltonian S)) t := by
  have hn : HasDerivAt (fun s ↦ U.Q (-s)) (-(U.J * U.Q (-t) * hamiltonian S)) t := by
    have he := (U.diff (-t)).scomp t (h := fun s : ℝ ↦ -s) (hasDerivAt_id' t).fun_neg
    rw [neg_one_smul] at he
    exact he
  have h := ((U.diff t).mul_const A).fun_mul hn
  refine h.congr_deriv ?_
  rw [mul_neg,← sub_eq_add_neg]
  rw [τ,mul_sub,sub_mul,mul_sub]
  rw [mul_assoc U.J (U.Q (-t)),← U.ham_comm (-t)]
  simp only [← mul_assoc]
  rw [mul_assoc (U.Q t) A U.J,← ha,← mul_assoc (U.Q t) U.J,← U.i_comm t]

end Flow
end Laughlin.Transport
