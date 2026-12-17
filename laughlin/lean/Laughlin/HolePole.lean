import Laughlin.RowKernel
import Laughlin.HoleIsometry

/-! # The annihilator at the spin origin is deletion of orbital zero -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
open Jets

theorem at_zero (q : ℕ) : ψ B o q 0 o = 1 := by
  simp [ψ,Split.field,B.center_h,scale]

theorem off_zero (i : Fin (q+1)) (hi : i ≠ 0) : ψ B o q i o = 0 := by
  simp [ψ,Split.field,zero_pow (show i.val ≠ 0 from fun h ↦ hi (Fin.ext h))]

theorem at_pole (w : Space (k+2+1)) : (system B o k).down o w = erase 0 w := by
  rw [down_apply,lower_apply,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [coordinate,at_zero,one_smul]
  exact fun i _ hi ↦ by rw [coordinate,off_zero B o i hi,zero_smul]

theorem pole : Hole (LinearMap.ker ((system B o k).down o).toLinearMap) := by
  intro w
  rw [empty_iff,← at_pole B o k]
  rfl

end Laughlin.Occupied
