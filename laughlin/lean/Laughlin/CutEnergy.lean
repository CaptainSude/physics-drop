import Laughlin.CutCylinder

/-! # The compressed column is the actual restriction of the unpinned energy -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X)
variable (h : n ≤ q+1) (P : Columns (q+1)) (a : Rows q n)
variable {B o h P a}

theorem at_one (x : Space n) (r : Bool) (y : X) :
    c B o h P 1 r y x = lower (Cut.restrict h P (spin B o q r y)) x := by
  change lower (slot B o h P 1 r y) x = _
  unfold slot Cut.restrict
  simp

theorem measured_norm (A : Measured B o h P a) (x : Space n) (y : X) :
    ‖∑ l, ψ B o (2*q-2) l y • D a 1 x l‖ =
      ‖∑ l, ψ B o (2*q-2) l y • row q (l.val+1) (J h P x)‖ := by
  rw [← coordinates A,Jets.pair,← pair_coordinates]
  change _ = ‖lower (spin B o q true y) (lower (spin B o q false y) _)‖
  rw [at_one,at_one,intertwine,intertwine,LinearIsometry.norm_map]

theorem rows_energy (hq : 2 ≤ q) (w : Space (q+1)) :
    (∑ l : Fin (2*q-2+1), ‖row q (l.val+1) w‖^2) = H q w := by
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,(Nat.sub_add_cancel hq).symm⟩
  exact row_sum k w

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem energy (hq : 2 ≤ q) (A : Measured B o h P a) (x : Space n) :
    ‖D a 1 x‖^2 = H q (J h P x) := by
  apply mul_left_cancel₀ (show ((↑(2*q-2:ℕ):ℝ)+1)⁻¹ ≠ 0 from by positivity)
  rw [← rows_energy hq,PiLp.norm_sq_eq_of_L2,← parseval B o,← parseval B o]
  exact integral_congr_ae (.of_forall fun y ↦ congrArg (·^2) (measured_norm A x y))

end Laughlin.Occupied.Cut
