import Laughlin.CutRelabel
import Laughlin.UnitSmooth

/-! # Keeping an initial set of orbitals and counting its complement -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable (h : n ≤ m) (P : Columns m) (w : Space m)

def mask (i : Fin m) : ℝ := if i ∈ initial h then 1 else 0
theorem binary : Binary (mask h) := fun i ↦ by unfold mask; split <;> simp

def tail := univ \ initial h

theorem missing_eq (I : Occupation m) :
    missing (mask h) I = ∑ i ∈ tail h, if i ∈ I then (1:ℝ) else 0 := by
  rw [sum_ite_mem,missing]
  have he (i) : 1 - mask h i = if i ∈ tail h then 1 else 0 := by
    by_cases hi : i ∈ initial h <;> simp [mask,tail,hi]
  simp_rw [he]
  rw [sum_ite_mem,inter_comm]

theorem codim : missing (mask h) univ = ↑(m-n:ℕ) := by
  simp [missing_eq,tail,initial,card_sdiff_of_subset]

theorem ext_mask (I : Occupation m) :
    extWeight (mask h) I = if I ⊆ initial h then 1 else 0 := by
  split
  · rename_i he
    exact prod_eq_one fun i hi ↦ if_pos (he hi)
  rename_i he
  obtain ⟨i,hi,ho⟩ := not_subset.mp he
  exact prod_eq_zero hi (if_neg ho)

def inclusion : Space n →ₗᵢ[ℝ] Space m where
  toLinearMap := (J h P).toLinearMap.restrictScalars ℝ
  norm_map' := (J h P).norm_map

theorem include_apply (x) : inclusion h P x = J h P x := rfl
theorem inverse_inclusion (x) : P.real.symm (inclusion h P x) = extend h x :=
  P.real.symm_apply_apply _

theorem entire (w : Space m) : J le_rfl P w = P.Y w := by
  rw [J_eq]
  congr 1
  refine PiLp.ext fun I ↦ ?_
  have he : push (n := m) le_rfl I = I :=
    (show I.map (Function.Embedding.refl _) = I from by simp)
  exact (congrArg (fun K ↦ copy le_rfl w K) he.symm).trans (at_push le_rfl w I)

end Laughlin.Occupied.Cut
