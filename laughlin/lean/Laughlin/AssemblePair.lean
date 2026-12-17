import Laughlin.BalancedBasis

/-! # Comparing the physical columns by changing coordinates -/
noncomputable section
open Real MeasureTheory Polynomial
namespace Laughlin.Jets
open Axis

variable {X E Y : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n q : ℕ} {S : ℝ} {A B : E →ₗ[ℝ] Y} {a b : ℂ}

namespace Frame
variable (F : Frame n q S a b)

include F in
theorem nonnegative : 0 ≤ S := (Nat.cast_nonneg q).trans F.scale'

theorem moved_degree (i) : (F.target i).natDegree ≤ q :=
  (natDegree_C_mul_le ..).trans (F.degree a i)

def comparisonData (U : Table μ q S F.source B) (V : Table μ q S F.target A) :
    PairChart μ B A where
  n := n
  q := q
  S := S
  a := a
  b := b
  F := F
  D := V.rotated (V.change U)
  coh := V.coherent _
  occ := V.occupations _
  r := Fintype.card (Occupation n)
  coeff u := incidences q S (U.basis u)
  reference u := U.measured_one F.nonnegative (F.degree b) u
  moved u := by
    change ‖V.D F.s (V.change U u)‖^2 = _
    rw [V.measured F.nonnegative F.moved_degree,F.scaled,V.basis_change]
  rotate := V.change U
  target u := V.physical _

end Frame
end Laughlin.Jets
