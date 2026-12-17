import Laughlin.FockVacuum

/-! # The normalization of every exterior power by induction -/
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
namespace Vacuum
variable (W : Vacuum D₀ q)
include W

theorem resolution [IsProbabilityMeasure μ] (G : FreeFlow T α) {w : E}
    (hw : D₀.Q w = (r:ℝ) • w) :
    units q r * (∫ y, ‖contract T.down y w‖^2 ∂configMeasure μ r) = ‖w‖^2 := by
  induction r generalizing w with
  | zero => simp [contract,units]
  | succ r ih =>
    have h (x : X) := ih (D₀.fewer hw x)
    have hn := W.number w
    rw [hw,real_inner_smul_right,real_inner_self_eq_norm_sq] at hn
    rw [Plasma.integral_cons (G.chain_int (r+1) w)]
    simp_rw [front,ContinuousLinearMap.mul_apply]
    apply mul_left_cancel₀ (show (↑(r+1:ℕ):ℝ) ≠ 0 by positivity)
    rw [← mul_assoc,step,mul_assoc,← integral_const_mul]
    simp_rw [h]
    exact hn.symm

end Vacuum
end Laughlin.Transport.Orbital
