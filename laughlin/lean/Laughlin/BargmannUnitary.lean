import Laughlin.BargmannTransport

/-! # The unitary action on the planar sector and its angular characters -/
noncomputable section
namespace Laughlin.Bargmann
open Finset Real Rim Droplet Chart Filter
open scoped ComplexConjugate Topology InnerProductSpace
variable {n k j q N : ℕ} {s t : ℝ}
open Braid

private theorem bound (n : ℕ) (t : ℝ) (x : exterior n) :
    ‖((insert n).comp (turn n t)) x‖ ≤ 1 * ‖insert n x‖ := by
  rw [LinearMap.comp_apply,rotation_bound,one_mul]

def angular (n : ℕ) (t : ℝ) := (extend _ _ (bound n t)).choose

theorem angular_insert (t : ℝ) (x : exterior n) :
    angular n t (insert n x) = insert n (turn n t x) :=
  (extend _ _ (bound n t)).choose_spec x

theorem undone (x : H n) (t : ℝ) : angular n (-t) (angular n t x) = x := by
  refine (dense n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
  rw [angular_insert,angular_insert,inverse]

theorem angular_norm (x : H n) (t : ℝ) : ‖angular n t x‖ = ‖x‖ := by
  refine (dense n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
  rw [angular_insert,rotation_bound]

def U (n : ℕ) (t : ℝ) : H n ≃ₗᵢ[ℂ] H n where
  toFun := angular n t
  invFun := angular n (-t)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := undone x t
  right_inv x := by simpa only [neg_neg] using undone x (-t)
  norm_map' x := angular_norm x t

theorem U_insert (t : ℝ) (x : exterior n) :
    U n t (insert n x) = insert n (turn n t x) := angular_insert _ _

theorem pure (t : ℝ) {A : Sheet n} (ha : A ∈ (core n).sheets) (hh : Split.Pure j A.eval) :
    U n t (ket A) = character n t j • ket A := by
  rw [ket_eq ha,U_insert,← map_smul]
  apply same
  funext z
  change poly n (shift n t (repr A ha).val) z = poly n (character n t j • raw A) z
  rw [turn_value,map_smul,Pi.smul_apply,smul_eq_mul,eval]
  change _ * poly n (raw A) _ = _
  rw [eval,hh,← mul_assoc,← character_pow]

end Laughlin.Bargmann
