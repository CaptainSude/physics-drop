import Laughlin.BargmannRotate

/-! # Covariance of the full time-dependent Hamiltonian -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Braid
open ContinuousLinearMap

theorem transported (t : ℝ) (z : ℂ) (x y : exterior (n+1)) :
    inner ℂ (insert _ (turn _ t x)) (pin n (z * phase (π*t)) (insert _ (turn _ t y))) =
      inner ℂ (insert _ x) (pin n z (insert _ y)) := by
  simp only [pin_inner,probe,remove_insert]
  exact transfer t _ _ (pin_gram _ _) x y

theorem matrix_rotation (s t : ℝ) (x y : H (n+1)) :
    inner ℂ (U _ t x) (hamiltonian n s t (U _ t y)) = inner ℂ x (hamiltonian n s 0 y) := by
  refine (dense _).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
  intro u v
  have he : position s t = position s 0 * phase (π*t) := by rw [initial]; rfl
  simp only [U_insert,hamiltonian,add_apply,inner_add_right]
  rw [Pair.fixed,he,← neg_mul,transported,transported]

theorem covariant (s t : ℝ) (y : H (n+1)) :
    hamiltonian n s t (U _ t y) = U _ t (hamiltonian n s 0 y) := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨x,rfl⟩ := (U _ t).surjective x
  rw [LinearIsometryEquiv.inner_map_map,matrix_rotation]

theorem refinement (z : ℂ) (x y : H (n+1)) :
    (inner ℂ x (pin n z y)).re = (sensors n).pin z x y := by
  rw [pin_inner]
  exact (real_inner_eq_re_inner ℂ (probe n z x) (probe n z y)).symm

theorem difference (s t : ℝ) (x y : H (n+1)) :
    (inner ℂ x (hamiltonian n s t y)).re - (inner ℂ x (hamiltonian n s 0 y)).re =
      (sensors n).pin (position s t) x y + (sensors n).pin (-position s t) x y -
      ((sensors n).pin (position s 0) x y + (sensors n).pin (-position s 0) x y) := by
  simp only [← refinement,hamiltonian,add_apply,inner_add_right,Complex.add_re]
  ring

def rotation (n) (hs : 0 < s) : Rotation (model n hs) where
  U := U _
  H := hamiltonian n s
  F := sensors n
  homogeneous t _ h _ hj := pure t h hj
  covariance := covariant s
  pins := difference s

end Laughlin.Bargmann
