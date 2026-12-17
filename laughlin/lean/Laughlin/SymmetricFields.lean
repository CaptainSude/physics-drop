import Laughlin.SymmetricMeasurable

/-! # The full phase-dependent field algebra on the finite occupation space -/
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

theorem atom_car (l r : Label X) (w : Space (k+2+1)) :
    operator B o (k+2) l (operator B o (k+2) r w) +
      operator B o (k+2) r (operator B o (k+2) l w) =
        Label.car B o k l r • w := by
  simp only [operator,column_apply,car,Label.car]
  rw [commute (pack (atom B o (k+2) l)) (pack (atom B o (k+2) r))]
  rw [atom,atom,overlap]
  rfl

theorem column_comm (b : Bool) (z : Block q) :
    J (q+1) * column q b z = column q b z * J (q+1) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,J_apply,J_apply,
    column_apply,column_apply,map_smul]

def system : Transport.Orbital.Fields (Space (k+2+1)) B o k where
  J := J _
  f := operator B o (k+2)
  measurable := regular B o (k+2)
  complex _ := column_comm _ _
  adj l u v := adj_real l.create (pack (atom B o (k+2) l)) u v
  car l r := ContinuousLinearMap.ext fun w ↦ (atom_car B o k l r w).trans (scalar _ _)

theorem down_apply (x : X) (w : Space (k+2+1)) :
    (system B o k).down x w = lower (pack (ground (k+2) (ray B o x))) w := by
  simp only [Transport.Orbital.Fields.down,system,operator,atom,atPoint,one_smul,column_apply]
  rfl

theorem lower_value (x : X) (w : Space (k+2+1)) :
    (system B o k).lower x w = lower (pack (excited (k+2) (ray B o x))) w := by
  simp only [Transport.Orbital.Fields.lower,system,operator,atom,atPoint,one_smul,column_apply]
  rfl

end Laughlin.Occupied
