import Laughlin.OccupationColumns

/-! # Canonical anticommutators with their complex coefficients -/
noncomputable section
namespace Laughlin.Occupied
open Jets Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable {x y : Space n} {c : ℂ}
variable {u v w : Fin n → ℂ}

theorem expand (X Y : Fin n → End n) (u v : Fin n → ℂ) (x : Space n) :
    (∑ i, u i • X i : End n) ((∑ j, v j • Y j : End n) x) +
    (∑ j, v j • Y j : End n) ((∑ i, u i • X i : End n) x) =
      ∑ i, ∑ j, (u i * v j) • (X i (Y j x) + Y j (X i x)) := by
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,
    map_smul,smul_sum,smul_smul]
  conv_lhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [smul_add,mul_comm (v j)]

theorem lower_lower (u v : Fin n → ℂ) (x : Space n) :
    lower u (lower v x) + lower v (lower u x) = 0 := by
  unfold lower
  rw [expand]
  simp only [erase_anti,smul_zero,sum_const_zero]

theorem upper_upper (u v : Fin n → ℂ) (x : Space n) :
    raise u (raise v x) + raise v (raise u x) = 0 := by
  unfold raise
  rw [expand]
  simp only [put_anti,smul_zero,sum_const_zero]

theorem lower_upper (u v : Fin n → ℂ) (x : Space n) :
    lower u (raise v x) + raise v (lower u x) = dot v u • x := by
  rw [lower,raise,expand,dot,sum_smul]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ _),mixed,if_pos rfl,mul_comm]
  intro j _ h
  rw [mixed,if_neg h.symm,smul_zero]

theorem nil (u : Fin n → ℂ) (x : Space n) : lower u (lower u x) = 0 := by
  have h := lower_lower u u x
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem car (b c : Bool) (u v : Fin n → ℂ) (x : Space n) :
    field b u (field c v x) + field c v (field b u x) =
      (if b = c then (0:ℂ) else if c then dot v u else dot u v) • x := by
  cases b <;> cases c <;> simp only [field,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
    lower_lower,upper_upper,lower_upper,zero_smul]
  rw [add_comm,lower_upper]

end Laughlin.Occupied
