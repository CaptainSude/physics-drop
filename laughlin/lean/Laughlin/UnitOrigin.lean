import Laughlin.UnitFields

/-! # The lift of the identity fixes every state including its phase -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}
namespace Columns
variable (P : Columns n)
variable {I L : Occupation n}

theorem put_ket (hi : Leading i I) : put i (ket I) = ket (insert i I) := by
  apply PiLp.ext
  intro L
  rw [put_apply,ket_at,ket_at]
  by_cases h : L = insert i I
  · subst L
    rw [if_pos (mem_insert_self ..),erase_insert hi.notMem,sgn_insert hi.notMem,
      if_neg (lt_irrefl _),hi.sign,if_pos rfl,if_pos rfl,one_mul]
  rw [if_neg h]
  split
  · rename_i hL
    rw [if_neg (show L.erase i ≠ I from fun he ↦ h (by rw [← he,insert_erase hL])),mul_zero]
  rfl

variable (he : ∀ i j, P.U i j = if i = j then 1 else 0)
include he

theorem put_unit (i : Fin n) (x : Space n) : raise (P.U i) x = put i x := by
  rw [raise_apply,sum_eq_single_of_mem i (mem_univ _),he,if_pos rfl,map_one,one_smul]
  exact fun j _ h ↦ by rw [he,if_neg h.symm,map_zero,zero_smul]

theorem state_unit (I : Occupation n) : P.state I = ket I := by
  induction I using Finset.induction_on_min with
  | h0 => exact P.empty
  | step i I hi ih => rw [create P hi,put_unit P he,ih,put_ket hi]

theorem initial (x : Space n) : P.Y x = x := by
  simp_rw [Y_apply,state_unit P he,decompose]

end Columns
end Laughlin.Occupied
