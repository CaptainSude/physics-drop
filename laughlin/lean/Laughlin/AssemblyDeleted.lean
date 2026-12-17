import Laughlin.AssemblyFree
import Laughlin.OnePin

/-! # The adjacent-flux input in the common representation -/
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
open Jets Deletion

/-- Here the lower bound is at flux q−1. The form identity at flux
q is the ordinary coherent decomposition in the rotated basis. -/
theorem Bulk.fromRows {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Bulk T α) (F : Fock (k+2) H)
    (old_gap : Lower (F.col (old (k+2))) 5)
    (L : X → Jets.Lift μ 1 (F.col (cg (k+2))) E Y)
    (form : ∀ x v, (L x).jetEnergy v = T.energy v + ‖T.down x v‖^2) :
    Single T pinCost where
  one_le := pin_ge
  single x := Deletion.single F (L x) (C := (T.down x).toLinearMap)
    (form x) G.bound (Bulk.zero T) old_gap

end Laughlin.Transport.Orbital
