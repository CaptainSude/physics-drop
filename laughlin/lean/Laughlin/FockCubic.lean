import Laughlin.FockSecond

/-! # The coherent integral forces a cubic electron zero -/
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
open Polynomial
include Z

/-- Evaluate the remaining particles by an arbitrary fixed readout.
The first annihilation is at the point z. The second varies. -/
theorem cubic [IsFiniteMeasure μ] (G : FreeFlow T α) {w : E} (hw : w ∈ T.null)
    (f : E →L[ℝ] ℂ) (P : Polynomial ℂ)
    (h : ∀ t, P.eval t = f (L.col g t (L.col g z w))) :
    (Polynomial.X - Polynomial.C z)^3 ∣ P := by
  have hd (t : ℝ) : P.derivative.eval (z+t) =
      f (L.slope g (z+t) (L.col g z w)) := by
    have h₁ := horizontal P z t
    simp_rw [h] at h₁
    have h₂ := f.hasFDerivAt.comp_hasDerivAt t
      ((L.speed g z t).clm_apply (hasDerivAt_const t (L.col g z w)))
    simp only [map_zero,add_zero] at h₂
    exact h₁.unique h₂
  obtain ⟨W,ha⟩ := L.accel g z
  have h₂ := f.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (ha.clm_apply (hasDerivAt_const 0 (L.col g z w)))
  have h₁ := horizontal P.derivative z 0
  simp_rw [hd] at h₁
  apply triple
  · rw [h,Z.diagonal g,map_zero]
  · simpa only [Complex.ofReal_zero,add_zero,L.collision g G hw,map_zero] using hd 0
  simpa only [Complex.ofReal_zero,add_zero,map_zero,Z.second g G hw ha] using h₁.unique h₂

end Exterior
end Laughlin.Transport.Orbital
