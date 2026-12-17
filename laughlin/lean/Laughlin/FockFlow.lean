import Laughlin.FockColumns

/-! # The free complex structure, with no gap assumption -/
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

/-- All spectral data needed to identify the polynomial kernel.
At finite volume only the complex structure of the flow is used. -/
structure FreeFlow (T : Fields E B a k) (α : Type*) [Fintype α] [Zero α] where
  free : Resolution α T.energy T.null
  U : Flow free
  hu : U.J = T.J

def Bulk.forget (G : Bulk T α) : FreeFlow T α where
  free := G.free
  U := G.U
  hu := G.hu


end Laughlin.Transport.Orbital
