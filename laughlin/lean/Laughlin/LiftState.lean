import Laughlin.LiftFrame
import Laughlin.ReducedMotion

/-! # The canonical normalized section and its horizontal lift in the physical sector -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics
open scoped RealInnerProductSpace
variable {E α β X Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {K t ℓ r : ℝ} {n m : ℕ} {z v : ℝ → Config 2}
  {A : Motion E} {V : Submodule ℝ E} {J : Op E}


open Braid Real
namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J (n+2) 2)
  (h : V ≠ ⊥) (H : Single M.T K) {b T : ℝ} (track : Track r b z v)

omit [IsProbabilityMeasure μ] in
theorem same (M : Medium α B a V J (n+2) 2) : M.G.U.J = J :=
  M.G.hu.trans M.imaginary.symm

def sectionPath (z : ℝ → Config 2) (t : ℝ) := M.normal h (z t)

def horizontal (z : ℝ → Config 2) := M.G.U.lift (M.sectionPath h z)

include track in
theorem smooth : ContDiff ℝ 2 (M.sectionPath h z) := by
  apply unit_vector _ (fun _ ↦ (M.metric h).norm_pos B.area _)
  apply V.subtypeL.contDiff.comp (f := (M.basis h).f ∘ z)
  apply smooth_complex (M.basis h).read
  · intro x hx
    exact (M.basis h).faithful _ _ fun i ↦ by rw [hx,map_zero]
  intro x
  simp only [Function.comp_apply,Section.section_eq]
  exact wave_smooth track.circular x

theorem horizontal_norm (z : ℝ → Config 2) (s : ℝ) : ‖M.horizontal h z s‖ = 1 := by
  rw [horizontal,M.G.U.lift_norm]
  exact M.unit h (z s)

theorem mem (z : ℝ → Config 2) (s : ℝ) : M.horizontal h z s ∈ V := by
  rw [horizontal,Flow.lift,M.G.U.apply_R,M.same]
  have hm : M.sectionPath h z s ∈ V := M.belongs h _
  exact V.add_mem (V.smul_mem _ hm) (V.smul_mem _ (M.stable _ hm))

theorem eigen (z : ℝ → Config 2) (s : ℝ) : M.H (z s) (M.horizontal h z s) = 0 := by
  rw [horizontal,Flow.lift,M.G.U.apply_R,M.same,sectionPath,map_add,map_smul,map_smul,
    M.charge,M.at_zero,map_zero,smul_zero,smul_zero,zero_add]

end Medium
end Laughlin.Transport.Assembly
