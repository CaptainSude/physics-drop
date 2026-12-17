import Laughlin.OccupationReal

/-! # Number operator and its orbital sum in the explicit basis -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}

def Q (n : ℕ) : End n := ∑ i, put i * erase i

theorem Q_sum (x : Space n) : Q n x = ∑ i, put i (erase i x) := by
  simp only [Q,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]

theorem Q_apply (x : Space n) (I) : Q n x I = (I.card:ℂ) * x I := by
  rw [Q_sum,sum_apply]
  simp only [projection,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem number (x : Space n) : inner ℝ x (Q n x) = ∑ i, ‖erase i x‖^2 := by
  rw [Q_sum,inner_sum]
  apply sum_congr rfl
  intro i _
  have h : inner ℝ (erase i x) (erase i x) = inner ℝ x (put i (erase i x)) :=
    by rw [real_inner,real_inner,adj]
  rw [← h,real_inner_self_eq_norm_sq]

theorem down (i : Fin n) (x : Space n) :
    Q n (erase i x) = erase i (Q n x) - erase i x := by
  apply PiLp.ext
  intro I
  rw [PiLp.sub_apply,Q_apply,erase_apply,erase_apply]
  by_cases hi : i ∈ I
  · simp [hi]
  rw [if_neg hi,if_neg hi,Q_apply,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

theorem up (i : Fin n) (x : Space n) :
    Q n (put i x) = put i (Q n x) + put i x := by
  apply PiLp.ext
  intro I
  rw [PiLp.add_apply,Q_apply,put_apply,put_apply]
  by_cases hi : i ∈ I
  · rw [if_pos hi,if_pos hi,Q_apply,card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
    ring
  simp [hi]

end Laughlin.Occupied
