import Laughlin.CutRow

/-! # The two deletion signs in each rectangular row -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}

def matrix (a : Rows q n) (I : Occupation n) (l : Fin (2*q-2+1)) (i j : Fin n) :=
  Axis.sign I i j * a i j l

theorem read (a : Rows q n) (t : Fin n → ℝ) (w : Space n) :
    coeff (D a t w) = remove (matrix a) t w.ofLp := by
  funext I l
  rw [coeff,at_row,sum_apply,triangle,sum_filter,Fintype.sum_prod_type,remove]
  refine (sum_subset (subset_univ (univ \ I)) ?_).symm.trans ?_
  · intro i _ hi
    have hh : i ∈ I := by simpa using hi
    apply sum_eq_zero
    intro j _
    split
    · rw [PiLp.smul_apply,erase_apply,erase_apply]
      simp [hh]
    rfl
  apply sum_congr rfl
  intro i hi
  refine (sum_subset (subset_univ (univ \ insert i I)) ?_).symm.trans ?_
  · intro j _ hj
    have hh : j ∈ insert i I := by simpa only [mem_sdiff,mem_univ,true_and,not_not] using hj
    split
    · rename_i hl
      have hg := (mem_insert.mp hh).resolve_left hl.ne'
      rw [PiLp.smul_apply,erase_apply,if_pos hg,smul_zero]
    rfl
  apply sum_congr rfl
  intro j hj
  rw [matrix]
  split
  · rename_i hl
    rw [PiLp.smul_apply,ordered hl (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2,smul_eq_mul]
    ring_nf
    rfl
  rename_i hl
  simp [Axis.sign,hl]

def occ (a : Rows q n) : Occupations n (D a) where
  r := 2*q-2+1
  basis := WithLp.linearEquiv 2 ℝ _
  norm := norm_sq
  h := matrix a
  coeff := coeff
  faithful := faithful
  parseval := squares
  matrix := read a

end Laughlin.Occupied.Cut
