import Laughlin.ExactDiagonal

/-! # Converting the polynomial first derivative to a zero in the two-particle contraction -/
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
variable (W : Vacuum D₀ q) (G : FreeFlow T α) (Z : Exterior L)
open Function

include W G Z in
theorem slope_zero {p : Config m} {w : E}
    (hw : D₀.Q w = (↑(r+2:ℕ):ℝ) • w)
    (h : ∀ y : Config (r+2), evaluate L (north D a) W.f w y = wave p y) (z : ℂ) :
    L.slope (north D a) z (L.col (north D a) z w) = 0 := by
  have hd := (L.speed (north D a) z 0).clm_apply
    (hasDerivAt_const (0:ℝ) (L.col (north D a) z w))
  simp only [Complex.ofReal_zero,add_zero,map_zero] at hd
  have hg := D₀.Q.hasFDerivAt.comp_hasDerivAt 0 hd
  have hf (t : ℝ) := L.fewer D (L.fewer D hw z) (z+t)
  simp only [comp_def,hf] at hg
  apply W.inject G Z (north D a) (hg.unique (hd.const_smul (r:ℝ)))
  intro y
  have he := (W.f.comp (contract (L.col (north D a)) y)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hs := wave_collision p z y
  simp_rw [← h,evaluate,front,ContinuousLinearMap.mul_apply] at hs
  have hx (t : ℝ) : L.col (north D a) z (L.col (north D a) (z+t) w) =
      -L.col (north D a) (z+t) (L.col (north D a) z w) :=
    congrArg (fun A : Op E ↦ A w) (Z.swap (north D a) z (z+t))
  simp_rw [hx,map_neg] at hs
  exact neg_eq_zero.mp (he.neg.unique hs)

end Vacuum
end Laughlin.Transport.Orbital
