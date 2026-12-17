import Laughlin.Loop
import Laughlin.LiftPath

/-! # The normalized section and its parallel transport for any number of holes -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics
open scoped RealInnerProductSpace
variable {E α β X Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {K t ℓ r : ℝ} {n m : ℕ} {z : ℝ → Config m}
  {A : Motion E} {V : Submodule ℝ E} {J : Op E}


open Braid Real
namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J (n+2) m)
  (h : V ≠ ⊥) (H : Single M.T K) (P : Loop z) {C T u : ℝ}
  (L : Spin.Arc.Rates (M.H ∘ z) (C*√(n+2:ℕ)) (C*(n+2:ℕ)))

def sectionArc (z : ℝ → Config m) (t : ℝ) := M.normal h (z t)

def along (z : ℝ → Config m) := M.G.U.lift (M.sectionArc h z)

include P in
theorem sectionArc_smooth : ContDiff ℝ 2 (M.sectionArc h z) := by
  apply unit_vector _ (fun _ ↦ (M.metric h).norm_pos B.area _)
  apply V.subtypeL.contDiff.comp (f := (M.basis h).f ∘ z)
  apply smooth_complex (M.basis h).read
  · intro x hx
    exact (M.basis h).faithful _ _ fun i ↦ by rw [hx,map_zero]
  intro x
  simp only [Function.comp_apply,Section.section_eq,wave,holes,
    Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
  exact contDiff_const.mul (contDiff_prod fun i _ ↦
    contDiff_prod fun j _ ↦ contDiff_const.sub (P.smooth j))

theorem along_norm (z : ℝ → Config m) (s : ℝ) : ‖M.along h z s‖ = 1 := by
  rw [along,M.G.U.lift_norm]
  exact M.unit h (z s)

theorem along_mem (z : ℝ → Config m) (s : ℝ) : M.along h z s ∈ V := by
  rw [along,Flow.lift,M.G.U.apply_R,← M.star_action]
  have hm : M.sectionArc h z s ∈ V := M.belongs h _
  exact V.add_mem (V.smul_mem _ hm) (V.smul_mem _ (M.stable _ hm))

theorem along_eigen (z : ℝ → Config m) (s : ℝ) : M.H (z s) (M.along h z s) = 0 := by
  rw [along,Flow.lift,M.G.U.apply_R,← M.star_action,sectionArc,map_add,map_smul,map_smul,
    M.charge,M.at_zero,map_zero,smul_zero,smul_zero,zero_add]

end Medium
end Laughlin.Transport.Assembly
