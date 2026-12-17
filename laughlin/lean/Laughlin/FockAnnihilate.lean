import Laughlin.FockPass

/-! # The last contraction vanishes on the vacuum -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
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
variable [IsProbabilityMeasure μ] (D : Regular B)
namespace Vacuum
variable (W : Vacuum D₀ q) (G : Bulk T α) (Z : Exterior L)

include W
omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] in
theorem empty {w : E} (hw : D₀.Q w = 0) (x : X) : T.down x w = 0 := by
  have hl : D₀.Q (T.down x w) = - T.down x w := by
    unfold Fields.down
    rw [D₀.down,hw,map_zero,zero_sub]
  have h : 0 ≤ ⟪T.down x w,D₀.Q (T.down x w)⟫ := by
    rw [W.number]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ ↦ sq_nonneg _))
  rw [hl,inner_neg_right,real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp h) (sq_nonneg _)))

omit [FiniteDimensional ℝ E] in
theorem first {w : E} (hw : D₀.Q w = 0) (z t : ℂ) :
    W.f (L.col (north D a) z (T.up (project B a t) w)) =
      Encoding.reproducer q t z * W.f w := by
  rw [L.pass D _ _ W.phase,L.killed _ (W.empty hw _),map_zero,map_zero,sub_zero]

end Vacuum
end Laughlin.Transport.Orbital
