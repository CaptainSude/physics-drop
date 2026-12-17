import Laughlin.FockNorm

/-! # Vacuum readout and particle number -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Chart
variable {C : Affine μ d} {u v : Pair} {g : Columns B a C} {L : Encoding T q}
  {s p' : ℂ} {w₀ w₁ : E}
open Tracer
variable {V : Submodule ℝ E} {D₀ : Grading T V n} {r : ℕ}

/-- Holomorphic evaluation is defined by contracting to the vacuum.
The number operator is the integrated one-body occupation. -/
structure Vacuum (D₀ : Grading T V n) (q : ℕ) where
  f : E →L[ℝ] ℂ
  phase : linearPhase T.J f
  norm : ∀ w, D₀.Q w = 0 → ‖f w‖ = ‖w‖
  number : ∀ w, ⟪w,D₀.Q w⟫ = ((q:ℝ)+1) * ∫ x, ‖T.down x w‖^2 ∂μ

def units (q : ℕ) : ℕ → ℝ
  | 0 => 1
  | r+1 => ((q:ℝ)+1) / (r+1:ℕ) * units q r

theorem units_pos (q r : ℕ) : 0 < units q r := by
  induction r with
  | zero => exact one_pos
  | succ r ih => rw [units]; positivity

theorem step (q r : ℕ) :
    (r+1:ℕ) * units q (r+1) = ((q:ℝ)+1)*units q r := by
  rw [units]
  have h : (↑(r+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

namespace Grading
omit [FiniteDimensional ℝ E] in
theorem fewer (D₀ : Grading T V n) {w : E} (hw : D₀.Q w = (↑(r+1:ℕ):ℝ) • w)
    (x : X) : D₀.Q (T.down x w) = (r:ℝ) • (T.down x w) := by
  simpa only [Nat.cast_succ,add_sub_cancel_right] using D₀.dec hw false x

omit [FiniteDimensional ℝ E] in
theorem last (D₀ : Grading T V n) (y : Fin r → X) {w : E}
    (hw : D₀.Q w = (r:ℝ) • w) : D₀.Q (contract T.down y w) = 0 := by
  induction r generalizing w with
  | zero => simpa [contract] using hw
  | succ r ih =>
    rw [peel,ContinuousLinearMap.mul_apply]
    exact ih _ (D₀.fewer hw _)

end Grading
end Laughlin.Transport.Orbital
