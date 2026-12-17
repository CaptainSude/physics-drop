import Laughlin.UnitColumns

/-! # Unitary mixing of vector-valued rows -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}
namespace Columns
variable (P : Columns n)
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem mix (v : Fin n → G) :
    (∑ i, ‖∑ b, P.U i b • v b‖^2) = ∑ i, ‖v i‖^2 := by
  apply Complex.ofReal_injective
  have he (g : G) : (↑(‖g‖^2):ℂ) = inner ℂ g g := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K g).symm
  simp_rw [Complex.ofReal_sum,he,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp_rw [← sum_mul,complete]
  simp

theorem expand_sum (g : Fin n → G) (v : Fin n → ℂ) :
    ∑ b, P.act v b • g b = ∑ i, v i • ∑ b, P.U i b • g b := by
  simp_rw [at_slot,sum_smul,smul_sum,smul_smul]
  rw [sum_comm]

theorem lower_act (v : Fin n → ℂ) (x : Space n) :
    lower (P.act v) x = ∑ b, v b • lower (P.U b) x := by
  rw [lower_apply,expand_sum]
  exact sum_congr rfl fun b _ ↦ by rw [lower_apply]

end Columns
end Laughlin.Occupied
