import Laughlin.CoherentPlane

/-!
# The positive exchange in a planar number sector

The rotation includes the reference degree in the scalar phase.
It acts on every homogeneous polynomial by its angular character.
The field at a and at -a supplies the two time-dependent terms.
-/
noncomputable section
namespace Laughlin.Droplet
open Rim Split Transport MeasureTheory Filter Real Chart Finset
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {n k N j d : ℕ} {s t b ε δ : ℝ} {w : ℕ → ℝ}
attribute [local instance] InnerProductSpace.complexToReal
variable {P : Pool} {D : Core n} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open Braid
variable {C : ChartSpace D s E}

def position (s t : ℝ) := circle (flatRadius s) π t

structure Rotation (C : ChartSpace D s E) where
  U : ℝ → E ≃ₗᵢ[ℂ] E
  H : ℝ → E →L[ℂ] E
  F : Sensors E
  homogeneous : ∀ t A, A ∈ D.sheets → ∀ j, Pure j A.eval →
    U t (C.ket A) = phase ((Rim.level 2 n-(j:ℝ))*π*t) • C.ket A
  covariance : ∀ t x, H t (U t x) = U t (C.K x)
  pins : ∀ t x y, ⟪x,H t y⟫ - ⟪x,C.K y⟫ =
    F.pin (position s t) x y + F.pin (-position s t) x y -
      (F.pin (position s 0) x y + F.pin (-position s 0) x y)

def pinSpeed (s) := 8*flatRadius s*π

theorem pinSpeed_nn (s) : 0 ≤ pinSpeed s := by unfold pinSpeed flatRadius; positivity

theorem position_le (s t a) :
    ‖position s a-position s t‖ ≤ flatRadius s*(2*π*|t-a|) := by
  rw [norm_sub_rev,position,position,circle,circle,← mul_sub,norm_mul,
    Complex.norm_of_nonneg (show 0 ≤ flatRadius s from sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (Braid.phase_lipschitz _ _).trans_eq
  rw [← mul_sub,abs_mul,abs_of_pos pi_pos,mul_assoc]

namespace Rotation
variable (R : Rotation C)

theorem change (a t) (x y) :
    |⟪x,R.H a y⟫ - ⟪x,R.H t y⟫| ≤ pinSpeed s * |t-a| * ‖x‖ * ‖y‖ := by
  have he : ⟪x,R.H a y⟫ - ⟪x,R.H t y⟫ =
      (R.F.pin (position s a) x y-R.F.pin (position s t) x y) +
      (R.F.pin (-position s a) x y-R.F.pin (-position s t) x y) := by
    linarith only [R.pins a x y,R.pins t x y]
  rw [he]
  apply ((abs_add_le ..).trans (add_le_add (R.F.lipschitz ..) (R.F.lipschitz ..))).trans
  rw [neg_sub_neg,norm_sub_rev (position s t)]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (position_le s t a) (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg x)) (norm_nonneg y))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (position_le s t a) (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg x)) (norm_nonneg y)))
  unfold pinSpeed
  exact le_of_eq (by ring)

theorem character (hk : k ≤ n) (t) : R.U t (C.column k) =
    phase ((2*(k:ℝ))*π*t) • C.column k := by
  have hp : Pure (Rim.level 2 n - 2*k) (slot n k).eval := by
    simpa only [funext (Sheet.slot_eval n k)] using pure_part n k
  have he : (Rim.level 2 n:ℝ) - ↑(Rim.level 2 n - 2*k) = 2*(k:ℝ) := by
    rw [Nat.cast_sub (by rw [level_two]; omega)]
    push_cast; ring
  rw [ChartSpace.column,← Complex.coe_smul,map_smul,R.homogeneous _ _ (D.slots _) _ hp,he,
    smul_comm]

end Rotation
end Laughlin.Droplet
