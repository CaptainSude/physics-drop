import Laughlin.OccupationAnti

/-! # Arbitrary one-particle columns in holomorphic evaluation conventions -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}

def dot (u v : Fin n → ℂ) := ∑ i, conj (u i)*v i

def lower (u : Fin n → ℂ) : End n := ∑ i, u i • erase i
def raise (u : Fin n → ℂ) : End n := ∑ i, conj (u i) • put i

theorem lower_apply (u : Fin n → ℂ) (x : Space n) :
    lower u x = ∑ i, u i • erase i x := by
  simp only [lower,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

theorem raise_apply (u : Fin n → ℂ) (x : Space n) :
    raise u x = ∑ i, conj (u i) • put i x := by
  simp only [raise,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

theorem adjoint (u : Fin n → ℂ) (x y : Space n) :
    inner ℂ (lower u x) y = inner ℂ x (raise u y) := by
  rw [lower_apply,raise_apply,sum_inner,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_smul_right,adj]

theorem raises (u : Fin n → ℂ) (x y : Space n) :
    inner ℂ (raise u x) y = inner ℂ x (lower u y) := by
  rw [← inner_conj_symm,← adjoint,inner_conj_symm]

theorem dot_square (u : Fin n → ℂ) : dot u u = (↑(∑ i, ‖u i‖^2 : ℝ):ℂ) := by
  rw [dot,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ ↦ by rw [mul_comm,Complex.mul_conj,← Complex.sq_norm]

def field (b : Bool) (u : Fin n → ℂ) := if b then raise u else lower u

theorem field_adj (b : Bool) (u : Fin n → ℂ) (x y : Space n) :
    inner ℂ (field b u x) y = inner ℂ x (field (!b) u y) := by
  cases b
  · exact adjoint _ _ _
  exact raises _ _ _

end Laughlin.Occupied
