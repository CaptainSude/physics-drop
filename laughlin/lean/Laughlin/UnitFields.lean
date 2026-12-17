import Laughlin.UnitBasis

/-! # The lifted isometry intertwines arbitrary annihilation fields -/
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

theorem decompose (x : Space n) : (∑ I, x I • ket I) = x := by
  apply PiLp.ext
  intro J
  simp [sum_apply,ket_at]

theorem Y_ket (I : Occupation n) : P.Y (ket I) = P.state I := by
  simp [Y_apply,ket_at]

theorem erase_ket (i : Fin n) (I : Occupation n) :
    erase i (ket I) = if i ∈ I then sgn i I • ket (I.erase i) else 0 := by
  apply PiLp.ext
  intro J
  rw [erase_apply]
  by_cases hi : i ∈ I
  · rw [if_pos hi,PiLp.smul_apply,ket_at,ket_at]
    by_cases hj : J = I.erase i
    · subst J
      rw [if_neg (notMem_erase _ _),sgn_self,insert_erase hi,if_pos rfl,if_pos rfl]
      rfl
    rw [if_neg hj,smul_zero]
    split
    · rfl
    rename_i hx
    have hn : insert i J ≠ I := fun h ↦ hj (by rw [← h,erase_insert hx])
    rw [if_neg hn,mul_zero]
  have hn : insert i J ≠ I := fun h ↦ hi (by rw [← h]; exact mem_insert_self ..)
  simp [hi,ket_at,hn]

theorem Y_delete (i : Fin n) (x : Space n) : P.Y (erase i x) = lower (P.U i) (P.Y x) := by
  rw [← decompose x,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [map_smul,map_smul,map_smul,map_smul,erase_ket,Y_ket,P.remove]
  by_cases hi : i ∈ I
  · rw [if_pos hi,if_pos hi,map_smul,Y_ket]
  rw [if_neg hi,if_neg hi,map_zero]

theorem Y_lower (v : Fin n → ℂ) (x : Space n) :
    P.Y (lower v x) = lower (P.act v) (P.Y x) := by
  rw [lower_apply,map_sum,P.lower_act]
  exact sum_congr rfl fun i _ ↦ by rw [map_smul,Y_delete]

end Columns
end Laughlin.Occupied
