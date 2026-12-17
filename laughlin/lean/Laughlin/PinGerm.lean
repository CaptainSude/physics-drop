import Laughlin.LinearResponse

/-! # First derivatives of a positive pin on its zero space -/
noncomputable section
namespace Laughlin.Transport
open Filter Dynamics
open scoped RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Submodule ℝ E} {B : ℝ → Op E} {W : Op E} {t : ℝ}

structure PinGerm (F : Submodule ℝ E) (B : ℝ → Op E) (W : Op E) (t : ℝ) : Prop where
  nonnegative : ∀ u x, 0 ≤ ⟪x,B u x⟫
  symmetric : ∀ u, Herm (B u)
  kernel : ∀ x ∈ F, B t x = 0
  diff : HasDerivAt B W t

namespace PinGerm
variable (P : PinGerm F B W t)
include P

theorem diff_entry (x y : E) :
    HasDerivAt (fun u ↦ ⟪x,B u y⟫) ⟪x,W y⟫ t := by
  have h := inner_deriv (hasDerivAt_const t x) (P.diff.clm_apply (hasDerivAt_const t y))
  simpa only [map_zero,add_zero,inner_zero_left] using h

theorem symm (x y : E) : ⟪x,W y⟫ = ⟪y,W x⟫ := by
  have he : (fun u ↦ ⟪x,B u y⟫) = fun u ↦ ⟪y,B u x⟫ :=
    funext fun u ↦ (P.symmetric u x y).trans (real_inner_comm ..)
  exact (P.diff_entry x y).unique (he.symm ▸ P.diff_entry y x)

theorem quadratic {x : E} (hx : x ∈ F) : ⟪x,W x⟫ = 0 := by
  have hh : IsLocalMin (fun u ↦ ⟪x,B u x⟫) t := by
    refine Eventually.of_forall fun u ↦ ?_
    change ⟪x,B t x⟫ ≤ ⟪x,B u x⟫
    rw [P.kernel _ hx,inner_zero_right]
    exact P.nonnegative u x
  exact hh.hasDerivAt_eq_zero (P.diff_entry x x)

theorem orthogonal [FiniteDimensional ℝ E] {w : E} (hw : w ∈ F) :
    F.starProjection (W w) = 0 := by
  apply F.starProjection_apply_eq_zero_iff.mpr
  apply (F.mem_orthogonal _).mpr
  intro x hx
  have h := P.quadratic (F.add_mem hx hw)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,P.quadratic hx,
    P.quadratic hw,P.symm w x] at h
  linarith only [h]

end PinGerm
end Laughlin.Transport
