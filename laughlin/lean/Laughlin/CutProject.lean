import Laughlin.CutMask

/-! # The diagonal occupation projector is exactly the range of the inclusion -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
variable (h : n ≤ m) (P : Columns m) (w : Space m)
variable (a : Rows q m)

theorem gamma (I : Occupation m) :
    P.real.symm ((occupation a P.real.symm).gamma (mask h) w) I =
      extWeight (mask h) I * P.real.symm w I := by
  let L := occupation a P.real.symm
  change L.basis (L.gamma (mask h) w) I = _
  rw [Occupations.gamma_basis,scaleOcc_apply]
  rfl

theorem fixed (x) :
    (occupation a P.real.symm).gamma (mask h) (inclusion h P x) = inclusion h P x := by
  apply P.real.symm.injective
  refine PiLp.ext fun I ↦ ?_
  rw [gamma,ext_mask,inverse_inclusion]
  split
  · simp
  rename_i hi
  rw [show extend h x I = 0 from outside h x hi,mul_zero]

theorem onto : ∃ x, inclusion h P x = (occupation a P.real.symm).gamma (mask h) w := by
  apply (contained h P _).mpr
  intro i hi
  let y := (occupation a P.real.symm).gamma (mask h) w
  have hz : erase i (P.real.symm y) = 0 := by
    apply (vacant _).mpr
    intro I hI
    rw [gamma,ext_mask,if_neg (fun hh ↦ hi (hh hI)),Complex.ofReal_zero,zero_mul]
  have he := P.Y_delete i (P.real.symm y)
  rw [hz,map_zero,← P.real_apply (P.real.symm y),P.real.apply_symm_apply] at he
  exact he.symm

end Laughlin.Occupied.Cut
