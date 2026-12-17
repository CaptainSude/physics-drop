import Laughlin.FockLocal

/-! # Smooth chart columns and a pointwise exclusion identity -/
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
namespace Encoding
variable (L : Encoding T q) (g : Columns B a C)

omit [FiniteDimensional ℝ E] in
theorem col_smooth : ContDiff ℝ 1 (L.col g) := by
  apply L.c.contDiff.comp
  apply contDiff_pi.mpr
  intro σ
  simp only [ground,word,change]
  exact contDiff_prod fun i _ ↦ (contDiff_id.mul contDiff_const).add contDiff_const

omit [FiniteDimensional ℝ E] in
theorem slope_smooth : ContDiff ℝ 1 (L.slope g) := by
  apply L.c.contDiff.comp
  apply contDiff_pi.mpr
  intro σ
  simp only [coefficient,change]
  apply ContDiff.sum
  intro I _
  exact contDiff_const.mul (contDiff_prod fun i _ ↦
    (contDiff_id.mul contDiff_const).add contDiff_const)

theorem collision [IsFiniteMeasure μ] (G : FreeFlow T α) {w : E} (hw : w ∈ T.null) (z : ℂ) :
    L.slope g z (L.col g z w) = 0 := by
  apply by_continuity B.area C (fun y ↦ L.slope g y (L.col g y w)) _ _ z
  swap
  · filter_upwards [C.ae,G.ae hw] with y hy he
    exact L.on_pair g _ (by rwa [hy])
  exact (L.slope_smooth g).continuous.clm_apply
    ((L.col_smooth g).continuous.clm_apply continuous_const)

end Encoding
end Laughlin.Transport.Orbital
