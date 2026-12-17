import Laughlin.UnitRemove

/-! # The transformed occupation family is orthonormal and complete -/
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

theorem diagonal (I L : Occupation n) :
    inner ℂ (P.state I) (P.state L) = if I = L then 1 else 0 := by
  induction I using Finset.induction_on_min generalizing L with
  | h0 => exact P.from_vacuum L
  | step i I hi ih =>
    have h : Leading i I := hi
    rw [create P h,raises,remove]
    by_cases he : insert i I = L
    · subst L
      rw [if_pos (mem_insert_self ..),erase_insert h.notMem,sgn_insert h.notMem,
        if_neg (lt_irrefl _),h.sign,one_smul,ih,if_pos rfl,if_pos rfl]
    rw [if_neg he]
    by_cases hx : i ∈ L
    · have hz : I ≠ L.erase i := fun e ↦ he (by rw [e,insert_erase hx])
      rw [if_pos hx,inner_smul_right,ih,if_neg hz,mul_zero]
    rw [if_neg hx,inner_zero_right]

def sumState : Space n →ₗ[ℂ] Space n where
  toFun x := ∑ I, x I • P.state I
  map_add' _ _ := by simp only [PiLp.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,smul_smul]

theorem sumState_apply (x : Space n) : P.sumState x = ∑ I, x I • P.state I := rfl

theorem sumState_metric (x y : Space n) :
    inner ℂ (P.sumState x) (P.sumState y) = inner ℂ x y := by
  rw [sumState_apply,sumState_apply,sum_inner,PiLp.inner_apply]
  apply sum_congr rfl
  intro I _
  rw [inner_sum,sum_eq_single_of_mem I (mem_univ _)]
  · rw [inner_smul_left,inner_smul_right,P.diagonal,if_pos rfl,mul_one,RCLike.inner_apply]
    exact mul_comm _ _
  intro L _ hn
  rw [inner_smul_left,inner_smul_right,P.diagonal,if_neg hn.symm,mul_zero,mul_zero]

def Y : Space n ≃ₗᵢ[ℂ] Space n :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := P.sumState
      norm_map' x := by
        change ‖P.sumState x‖ = ‖x‖
        rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),P.sumState_metric,← norm_eq_sqrt_re_inner] } rfl

theorem Y_apply (x : Space n) : P.Y x = ∑ I, x I • P.state I := rfl

end Columns
end Laughlin.Occupied
