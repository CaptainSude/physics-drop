import Laughlin.CutProject

/-! # The diagonal count is the sum of annihilator norms in the discarded modes -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable (h : n ≤ m) (P : Columns m) (w : Space m)

theorem deleted_norm (i : Fin m) :
    ‖erase i w‖^2 = ∑ I, (if i ∈ I then (1:ℝ) else 0) * ‖w I‖^2 := by
  apply Complex.ofReal_injective
  have hE : inner ℂ (erase i w) (erase i w) = (‖erase i w‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← hE,adj,PiLp.inner_apply,
    Complex.ofReal_sum]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [projection]
  split
  · rw [one_mul,Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  rw [inner_zero_right,zero_mul,Complex.ofReal_zero]

theorem basis_test (i) : ‖erase i (P.real.symm w)‖ = ‖lower (P.U i) w‖ := by
  rw [← P.Y.norm_map (erase i _),P.Y_delete,← P.real_apply,P.real.apply_symm_apply]

def cost (h : n ≤ m) (P : Columns m) (x : Space m) :=
  ∑ i ∈ tail h, ‖lower (P.U i) x‖^2

theorem count (a : Rows q m) :
    (occupation a P.real.symm).jet (mask h) w = cost h P w := by
  rw [Occupations.jet,cost]
  simp_rw [← basis_test,deleted_norm,missing_eq,sum_mul]
  rw [sum_comm]
  rfl

end Laughlin.Occupied.Cut
