import Laughlin.CutMatrix
import Laughlin.UnitFields

/-! # Annihilator bound and the change of orbital coefficients -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}

theorem width (u : Fin n → ℂ) (x : Space n) :
    ‖lower u x‖^2 + ‖raise u x‖^2 = (∑ i, ‖u i‖^2) * ‖x‖^2 := by
  apply Complex.ofReal_injective
  have he (w : Space n) : (↑(‖w‖^2):ℂ) = inner ℂ w w := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K w).symm
  rw [Complex.ofReal_add,Complex.ofReal_mul,he,he,he,adjoint,raises,
    ← inner_add_right,add_comm (raise u _),lower_upper,dot_square,inner_smul_right]

theorem contraction (u : Fin n → ℂ) (x : Space n) :
    ‖lower u x‖^2 ≤ (∑ i, ‖u i‖^2) * ‖x‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (width u x)

theorem line (u v : Fin n → ℂ) (x : Space n) :
    lower (u-v) x = lower u x - lower v x := by
  simp only [lower_apply,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem mass_row (P : Columns n) (v : Fin n → ℂ) :
    (∑ i, ‖dot (P.U i) v‖^2) = ∑ j, ‖v j‖^2 := by
  have h (i) : ‖dot (P.U i) v‖ = ‖∑ j, P.U i j • conj (v j)‖ := by
    rw [← RCLike.norm_conj (dot (P.U i) v)]
    simp only [dot,map_sum,map_mul,starRingEnd_self_apply,smul_eq_mul]
  simp_rw [h]
  rw [P.mix]
  simp

end Laughlin.Occupied.Cut
