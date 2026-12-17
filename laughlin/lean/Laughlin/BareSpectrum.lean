import Laughlin.BareIntegral

/-! # The bulk estimate and complex structure determine the unpinned spectral input -/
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
variable {m : ℕ} {p : Fin m → X} {r : ℝ}
namespace Fields
variable (T : Fields E B a k)


def bulk (sq : ∀ x, T.J (T.J x) = -x)
    (iso : ∀ x y, ⟪T.J x,T.J y⟫ = ⟪x,y⟫)
    (gap : ∀ x, defect T.null x ^ 2 ≤ 25 * T.energy x) :
    Bulk T (Diagonal.labels T.interaction) where
  free := Diagonal.source T.selfadjoint (fun _ ↦ Iff.rfl) (fun _ ↦ rfl)
  U := Diagonal.flow T.selfadjoint (fun _ ↦ Iff.rfl) (fun _ ↦ rfl) T.J sq iso T.imaginary
  hu := rfl
  unpinned := Diagonal.operator T.selfadjoint (fun _ ↦ Iff.rfl) (fun _ ↦ rfl)
  bound := gap

end Fields
end Laughlin.Transport.Orbital
