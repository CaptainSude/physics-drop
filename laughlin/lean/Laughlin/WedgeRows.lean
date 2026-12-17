import Laughlin.PairRows
import Laughlin.Exterior

/-!
# From orbital coordinates to all the rows of the pair column

The sign when removing i<j is fixed in the ordered occupation basis.
After summing over the unremoved particles, the same linear combination
of Wronskians works in every chart basis. This is important when the
two bases refer to different positions of the holes.
-/
noncomputable section
open Finset Real Polynomial
namespace Laughlin.Jets.Axis

variable {q n : ℕ} {S : ℝ} {p : Fin n → ℂ[X]}

def sign (I : Occupation n) (i j : Fin n) : ℂ :=
  if i < j then (-1 : ℂ)^((I.filter (· < i)).card + (I.filter (· < j)).card) else 0

def matrix (q : ℕ) (S : ℝ) (p : Fin n → ℂ[X]) (I : Occupation n)
    (k : Fin (2*q-2+1)) (i j : Fin n) :=
  sign I i j * row q (orbital q S (p i)) (orbital q S (p j)) k

def amplify (t : Fin n → ℝ) (p : Fin n → ℂ[X]) (i : Fin n) := C (t i : ℂ) * p i

def entry (q : ℕ) (S : ℝ) (x : Occupation n → ℂ) (I : Occupation n) (i j : Fin n) :=
  if i ∉ I ∧ j ∉ insert i I then
    scalar q S * sign I i j * x (insert j (insert i I)) else 0

def incidences (q : ℕ) (S : ℝ) (x : Occupation n → ℂ) :=
  entry q S x ∘ (Fintype.equivFin (Occupation n)).symm

theorem wr_amplify (t : Fin n → ℝ) (p : Fin n → ℂ[X]) (i j : Fin n) :
    wr (amplify t p i) (amplify t p j) =
      C ((t i : ℂ)*t j) * wr (p i) (p j) := by
  simp only [amplify,wr,derivative_C_mul,map_mul]
  ring

theorem row_remove (hq : 1 ≤ q) (hp : ∀ i, (p i).natDegree ≤ q)
    (t : Fin n → ℝ) (x : Occupation n → ℂ) (I : Occupation n)
    (k : Fin (2*q-2+1)) :
    remove (matrix q S p) t x I k =
      orbital (2*q-2) S (component (amplify t p) (entry q S x I)) k := by
  simp only [remove,orbital,component,finset_sum_coeff,coeff_C_mul,wr_amplify,mul_sum]
  refine (sum_congr (s₂ := univ \ I) rfl ?_).trans
    (sum_subset (subset_univ _) ?_)
  · intro i hi
    refine (sum_congr (s₂ := univ \ insert i I) rfl ?_).trans
      (sum_subset (subset_univ _) ?_)
    · intro j hj
      rw [entry,if_pos ⟨(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2⟩,
        matrix,row_eq hq (hp i) (hp j) (Nat.le_of_lt_succ k.isLt),orbital]
      ring
    intro j hj h
    simp only [mem_sdiff,hj,true_and,not_not] at h
    simp [entry,h]
  intro i hi h
  simp only [mem_sdiff,hi,true_and,not_not] at h
  simp [entry,h]

theorem column_remove (hq : 1 ≤ q) (hS : 0 ≤ S) (hp : ∀ i, (p i).natDegree ≤ q)
    (t : Fin n → ℝ) (x : Occupation n → ℂ) :
    ∑ I, rowEnergy (remove (matrix q S p) t x) I =
      column q S (amplify t p) (incidences q S x) := by
  unfold column
  apply Fintype.sum_equiv (Fintype.equivFin (Occupation n))
  intro I
  simp only [incidences,Function.comp_apply,Equiv.symm_apply_apply,rowEnergy,sq,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [row_remove hq hp,orbital_sq hS _ (Nat.le_of_lt_succ k.isLt)]

end Laughlin.Jets.Axis
