import Laughlin.OccupationModes

/-! # Toggling one orbital gives the adjoint identity and its number projector -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}

def flip (i : Fin n) (I : Occupation n) := if i ∈ I then I.erase i else insert i I

theorem flip_twice (i : Fin n) : Function.Involutive (flip i) := by
  intro I
  by_cases h : i ∈ I
  · simp [flip,h]
  simp [flip,h]

theorem adj (i : Fin n) (x y : Space n) :
    inner ℂ (erase i x) y = inner ℂ x (put i y) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Fintype.sum_equiv ((flip_twice i).toPerm _)
  intro I
  change inner ℂ (erase i x I) (y I) = inner ℂ (x (flip i I)) (put i y (flip i I))
  by_cases hi : i ∈ I
  · simp [erase_apply,put_apply,flip,hi]
  rw [flip,if_neg hi,put_apply,if_pos (mem_insert_self ..),erase_insert hi,erase_apply,
    if_neg hi,sgn_insert hi,if_neg (lt_irrefl _),RCLike.inner_apply,RCLike.inner_apply,
    map_mul,sgn_conj]
  ring

theorem projection (i : Fin n) (x : Space n) (I) :
    put i (erase i x) I = if i ∈ I then x I else 0 := by
  by_cases hi : i ∈ I
  · rw [put_apply,if_pos hi,erase_apply,if_neg (notMem_erase i I),sgn_self,insert_erase hi,
      sgn_mul,if_pos hi]
  simp [put_apply,hi]

theorem complement (i : Fin n) (x : Space n) (I) :
    erase i (put i x) I = if i ∈ I then 0 else x I := by
  by_cases hi : i ∈ I
  · simp [erase_apply,hi]
  rw [erase_apply,if_neg hi,put_apply,if_pos (mem_insert_self ..),sgn_insert hi,
    if_neg (lt_irrefl _),erase_insert hi,sgn_mul,if_neg hi]

theorem diagonal (i : Fin n) (x : Space n) : erase i (put i x) + put i (erase i x) = x := by
  apply PiLp.ext
  intro I
  rw [PiLp.add_apply,complement,projection]
  split <;> simp

end Laughlin.Occupied
