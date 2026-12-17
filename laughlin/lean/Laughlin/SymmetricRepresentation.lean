import Laughlin.SymmetricFields
import Laughlin.BareAdjacent

/-! # Realizing the spin encoding, exterior identities and number grading -/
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

def encoding : Encoding (system B o k) (k+2) where
  degree := rfl
  b := column (k+2) true
  c := column (k+2) false
  proj := project
  orthogonal := orthogonal
  car v u := by
    rw [project,unpack_norm]
    exact mass (pack v) u
  adj v x y := adj_real false (pack v) x y
  scale := column_scale
  act l h := by
    change _ = column _ l.create (atom B o _ l)
    rw [h]
    rfl

theorem exterior : Exterior (encoding B o k) where
  complex _ := column_comm _ _
  nil z := ContinuousLinearMap.ext (nil (pack z))

def grading (N : ℕ) : Grading (system B o k) (sector (k+2+1) N) N where
  Q := (Q (k+2+1)).restrictScalars ℝ
  sector v := mem_sector v N
  up j x v := inc (pack (atom B o (k+2) (atPoint true j x))) v
  down j x v := dec (pack (atom B o (k+2) (atPoint false j x))) v

end Laughlin.Occupied
