import Laughlin.FockKernel

/-! # Passing a coherent creator through one affine contraction -/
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
namespace Encoding
variable (L : Encoding T q)

def reproducer (q : ℕ) (t z : ℂ) :=
  ((normFactor t:ℂ)⁻¹)^q * (1 + conj t * z)^q

omit [FiniteDimensional ℝ E] in
theorem pass (z t : ℂ) {f : E →L[ℝ] ℂ} (hf : linearPhase T.J f) (w : E) :
    f (L.col (north D a) z (T.up (project B a t) w)) =
      reproducer q t z * f w - f (T.up (project B a t) (L.col (north D a) z w)) := by
  have hh : (↑(normFactor z ^ q):ℂ) *
      Label.car B a k (atPoint false false (project B a z)) (atPoint true false (project B a t)) =
        reproducer q t z := by
    rw [← L.degree]
    exact kernel B a k z t
  apply eq_sub_of_add_eq
  rw [L.north_col D,L.north_col D,map_smul,map_smul,map_smul,Complex.real_smul,
    Complex.real_smul,← mul_add,T.evaluate_car _ _ hf,← mul_assoc,hh]

omit [FiniteDimensional ℝ E] in
theorem fewer {w : E} (hw : D₀.Q w = (↑(r+1:ℕ):ℝ) • w) (z : ℂ) :
    D₀.Q (L.col (north D a) z w) = (r:ℝ) • L.col (north D a) z w := by
  rw [L.north_col D,map_smul,D₀.fewer hw,smul_comm]

end Encoding
end Laughlin.Transport.Orbital
