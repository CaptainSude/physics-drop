import Laughlin.FockWedge

/-! # Inserting one coherent orbital in the polynomial readout -/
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
open Interpolation
include Z

omit [FiniteDimensional ℝ E] in
theorem expansion {w : E} (hw : D₀.Q w = (r:ℝ) • w) (t : ℂ) (y : Config (r+1)) :
    evaluate L (north D a) W.f (T.up (project B a t) w) y =
      insertElectron (evaluate L (north D a) W.f w : Config r → ℂ) (Encoding.reproducer q t) y := by
  induction r generalizing w with
  | zero =>
    rw [at_zero,evaluate,evaluate,peel]
    simp only [contract,one_mul,ContinuousLinearMap.one_apply]
    exact W.first D (by simpa using hw) _ _
  | succ r ih =>
    rw [at_next]
    have h (x : Config r) : evaluate L (north D a) W.f w (Fin.cons (y 0) x) =
        evaluate L (north D a) W.f (L.col (north D a) (y 0) w) x := by
      rw [evaluate,front,ContinuousLinearMap.mul_apply,evaluate]
    simp_rw [h]
    rw [← ih (L.fewer D hw _) (Fin.tail y),evaluate,peel,ContinuousLinearMap.mul_apply]
    exact L.pass D (y 0) t
      (W.phase.after (complex_product (Z.col_complex (north D a)) (Fin.tail y))) w

end Vacuum
end Laughlin.Transport.Orbital
