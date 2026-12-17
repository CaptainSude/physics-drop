import Laughlin.OccupationGrade

/-! # Unitary columns, completeness and scalar transport -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}

structure Columns (n : ℕ) where
  U : Fin n → Fin n → ℂ
  axes : ∀ i j, dot (U i) (U j) = if i = j then 1 else 0

namespace Columns
variable (P : Columns n)

theorem complete (i j : Fin n) :
    (∑ b, conj (P.U b i) * P.U b j) = if i = j then 1 else 0 := by
  let M := Matrix.of P.U
  have he : M * M.conjTranspose = 1 := by
    ext r s
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [M,Matrix.conjTranspose_apply,Matrix.of_apply,Complex.star_def]
    simp_rw [mul_comm _ (conj _)]
    rw [← dot,P.axes]
    simp only [eq_comm (a := s) (b := r)]
  have hf := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ ↦ N i j) (Matrix.mul_eq_one_comm.mp he)
  simpa only [M,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Complex.star_def,
    Matrix.one_apply] using hf

def act : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v := ∑ i, v i • P.U i
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,smul_smul]

theorem at_slot (v : Fin n → ℂ) (i : Fin n) :
    P.act v i = ∑ b, v b * P.U b i := by
  change (∑ b, v b • P.U b) i = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem reconstruct (v : Fin n → ℂ) :
    P.act (fun i ↦ dot (P.U i) v) = v := by
  funext j
  rw [at_slot]
  simp only [dot,sum_mul]
  rw [sum_comm]
  simp_rw [mul_right_comm (conj _) (v _) _,← sum_mul,complete]
  simp

end Columns
end Laughlin.Occupied
