import Laughlin.FockImaginary

/-! # Constructing the vacuum from any nonzero vector of the target sector -/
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

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
theorem normalize {w : E} (h : D₀.Q w = 0) (hw : w ≠ 0) : W.initial := by
  let s := (W.f w)⁻¹
  have hn : W.f w ≠ 0 := norm_ne_zero_iff.mp
    ((W.norm w h).trans_ne (norm_ne_zero_iff.mpr hw))
  have hj : D₀.Q (T.J w) = 0 := by rw [D₀.imag,h,map_zero]
  have hh : D₀.Q (s.re • w + s.im • T.J w) = 0 := by
    rw [map_add,map_smul,map_smul,h,hj,smul_zero,smul_zero,zero_add]
  refine ⟨_,hh,by rw [D₀.imag,hh,map_zero],?_⟩
  rw [map_add,map_smul,map_smul,W.phase,Complex.real_smul,Complex.real_smul,
    ← mul_assoc,← add_mul,Complex.re_add_im]
  exact inv_mul_cancel₀ hn

include G in
theorem create_vacuum {w : E} (hw : w ∈ V) (hn : w ≠ 0) : W.initial := by
  have he : ∃ y : Fin n → X, contract T.down y w ≠ 0 := by
    by_contra! h
    have hh := W.resolution G ((D₀.sector _).mp hw)
    simp [h] at hh
    exact (pow_pos (norm_pos_iff.mpr hn) 2).ne hh
  obtain ⟨y,hy⟩ := he
  exact W.normalize (D₀.last y ((D₀.sector _).mp hw)) hy

end Vacuum
end Laughlin.Transport.Orbital
