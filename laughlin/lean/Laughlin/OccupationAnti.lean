import Laughlin.OccupationToggle

/-! # The exclusion principle and the mixed fermion sign -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}

theorem erase_anti (i j : Fin n) (x : Space n) :
    erase i (erase j x) + erase j (erase i x) = 0 := by
  apply PiLp.ext
  intro I
  rw [PiLp.add_apply,PiLp.zero_apply]
  by_cases hi : i ∈ I
  · simp [erase_apply,hi]
  by_cases hj : j ∈ I
  · simp [erase_apply,hj]
  by_cases h : i = j
  · subst i; simp [erase_apply]
  rw [erase_apply,if_neg hi,erase_apply,if_neg (by simp [Ne.symm h,hj]),erase_apply,if_neg hj,
    erase_apply,if_neg (by simp [h,hi]),sgn_insert hi,sgn_insert hj,insert_comm j i]
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [if_pos h',if_neg h'.not_gt]; ring
  rw [if_neg h'.not_gt,if_pos h']; ring

theorem different (h : i ≠ j) (x : Space n) :
    erase i (put j x) + put j (erase i x) = 0 := by
  apply PiLp.ext
  intro I
  rw [PiLp.add_apply,PiLp.zero_apply]
  by_cases hi : i ∈ I
  · simp [erase_apply,put_apply,hi,h]
  by_cases hj : j ∈ I
  · rw [erase_apply,if_neg hi,put_apply,if_pos (mem_insert_of_mem hj),
      put_apply,if_pos hj,erase_apply,if_neg (by simp [hi]),
      sgn_insert hi,sgn_erase hj,erase_insert_of_ne h]
    rcases lt_or_gt_of_ne h with h'|h'
    · rw [if_pos h',if_neg h'.not_gt]; ring
    rw [if_neg h'.not_gt,if_pos h']; ring
  simp [put_apply,erase_apply,h.symm,hj]

theorem mixed (i j : Fin n) (x : Space n) :
    erase i (put j x) + put j (erase i x) = if i = j then x else 0 := by
  split
  · subst i; exact diagonal j x
  next h => exact different h x

theorem put_anti (i j : Fin n) (x : Space n) :
    put i (put j x) + put j (put i x) = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_add_right,← adj,← adj,← adj,← adj,← inner_add_left,erase_anti,inner_zero_left,inner_zero_right]

end Laughlin.Occupied
