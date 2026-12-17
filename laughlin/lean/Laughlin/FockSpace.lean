import Laughlin.FockInterpolation

/-! # Complex linearity of the space of attainable wavefunctions -/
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
open Tracer
variable {V : Submodule ℝ E} {D₀ : Grading T V n} {r : ℕ}
namespace Vacuum
variable (W : Vacuum D₀ q) (G : FreeFlow T α) (Z : Exterior L) (g : Columns B a C)

/-- A vector in the zero particle sector with its phase fixed. -/
def initial (W : Vacuum D₀ q) :=
  ∃ w, D₀.Q w = 0 ∧ D₀.Q (T.J w) = 0 ∧ W.f w = 1

include Z in
omit [FiniteDimensional ℝ E] in
theorem imag (w : E) (y : Config r) :
    evaluate L g W.f (T.J w) y = Complex.I * evaluate L g W.f w y :=
  (W.phase.after (complex_product (Z.col_complex g) y)) w

def readings (W : Vacuum D₀ q) (G : FreeFlow T α) (Z : Exterior L) (g : Columns B a C)
    (r : ℕ) : Submodule ℂ (Config r → ℂ) where
  carrier := {h | ∃ w, D₀.Q w = (r:ℝ) • w ∧ D₀.Q (T.J w) = (r:ℝ) • T.J w ∧
    ∀ y, evaluate L g W.f w y = h y}
  zero_mem' := ⟨0,by simp,by simp,fun y ↦ by simp [evaluate]⟩
  add_mem' := by
    rintro h f ⟨w,hw,hj,he⟩ ⟨w',hw',hj',he'⟩
    refine ⟨w+w',by rw [map_add,hw,hw',smul_add],
      by rw [map_add,map_add,hj,hj',smul_add],fun y ↦ ?_⟩
    rw [Pi.add_apply,← he,← he']
    simp only [evaluate,map_add]
  smul_mem' := by
    rintro z h ⟨w,hw,hj,he⟩
    have hi : T.J (T.J w) = -w := by rw [← G.hu,G.U.square]
    refine ⟨z.re • w + z.im • T.J w,?_,?_,fun y ↦ ?_⟩
    · rw [map_add,map_smul,map_smul,hw,hj,smul_add,smul_comm z.re,smul_comm z.im]
    · rw [map_add,map_smul,map_smul,hi,map_add,map_smul,map_smul,map_neg,hw,hj,
        smul_add,smul_comm z.re,← smul_neg,smul_comm z.im]
    have hh := W.imag Z g w y
    rw [Pi.smul_apply,smul_eq_mul,← he]
    unfold evaluate at hh ⊢
    rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hh,
      Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]

theorem start (h : W.initial) : (fun _ ↦ 1) ∈ W.readings G Z g 0 := by
  obtain ⟨w,hw,hj,he⟩ := h
  exact ⟨w,by simpa using hw,by simpa using hj,fun y ↦ by simpa [evaluate,contract] using he⟩

end Vacuum
end Laughlin.Transport.Orbital
