import Laughlin.UnitState

/-! # The canonical anticommutators determine deletion in every rotated ket -/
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

theorem simplify (i j : Fin n) (x : Space n) :
    lower (P.U i) (raise (P.U j) x) =
      (if j = i then x else 0) - raise (P.U j) (lower (P.U i) x) := by
  rw [eq_sub_iff_add_eq,lower_upper,P.axes]
  by_cases h : j = i <;> simp [h]

theorem remove (i : Fin n) (I : Occupation n) :
    lower (P.U i) (P.state I) =
      if i ∈ I then sgn i I • P.state (I.erase i) else 0 := by
  induction I using Finset.induction_on_min with
  | h0 => simp [empty,vac_lower]
  | step j I hj ih =>
    have h : Leading j I := hj
    rw [create P h,P.simplify,ih,sgn_insert h.notMem]
    by_cases he : j = i
    · subst i
      simp [h.notMem,h.sign]
    rw [if_neg he,zero_sub,erase_insert_of_ne he]
    by_cases hi : i ∈ I
    · have hj' : Leading j (I.erase i) := fun b hb ↦ hj b (mem_of_mem_erase hb)
      rw [if_pos hi,if_pos (mem_insert_of_mem hi),if_pos (hj _ hi),create P hj',
        map_smul,neg_smul]
    simp [hi,Ne.symm he]

theorem from_vacuum (I : Occupation n) :
    inner ℂ (P.state ∅) (P.state I) = if ∅ = I then 1 else 0 := by
  induction I using Finset.induction_on_min with
  | h0 =>
    rw [empty,PiLp.inner_apply]
    simp [ket_at]
  | step i I hi _ =>
    rw [create P hi,← adjoint,empty,vac_lower,inner_zero_left,if_neg]
    exact (insert_nonempty i I).ne_empty.symm

end Columns
end Laughlin.Occupied
