import Laughlin.FockJet

/-! # Differentiating the pair constraint on the diagonal -/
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
namespace Exterior
variable (Z : Exterior L) (g : Columns B a C)
include Z

omit [FiniteDimensional ℝ E] in
theorem diagonal (z : ℂ) (w : E) : L.col g z (L.col g z w) = 0 :=
  congrArg (fun D : Op E ↦ D w) (Z.nil _)

omit [FiniteDimensional ℝ E] in
theorem double (z : ℂ) (w : E) : L.slope g z (L.slope g z w) = 0 :=
  congrArg (fun D : Op E ↦ D w) (Z.nil _)

theorem second [IsFiniteMeasure μ] (G : FreeFlow T α) {w : E} (hw : w ∈ T.null)
    {W : Op E} (ha : HasDerivAt (fun t : ℝ ↦ L.slope g (z+t)) W 0) :
    W (L.col g z w) = 0 := by
  have h := ha.clm_apply ((L.speed g z 0).clm_apply (hasDerivAt_const (0 : ℝ) w))
  simp only [Complex.ofReal_zero,add_zero,map_zero,L.collision g G hw,Z.double g] at h
  exact h.unique (hasDerivAt_const _ _)

end Exterior
end Laughlin.Transport.Orbital
