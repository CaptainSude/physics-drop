import Laughlin.LoopPath

/-! # Symmetry of the section closes the frame under all label permutations -/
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

def loopFrame : Frame (M.drive h H P L) where
  e := M.sectionArc h z
  de := deriv (M.sectionArc h z)
  derivative t := ((M.sectionArc_smooth h P).differentiable (by norm_num) t).hasDerivAt
  continuous := (M.sectionArc_smooth h P).continuous_deriv (by norm_num)
  unit t := M.unit h (z t)
  initial := (M.G.U.lift_initial (M.sectionArc h z)).symm
  closed := by
    obtain ⟨e,he⟩ := P.closed
    rw [sectionArc,sectionArc,he,normal,normal,(M.basis h).symmetric]
  skewJ := M.complex_skew

theorem loop_line (s : ℝ) : (M.loopFrame h H P L).InLine s := by
  let A := M.drive h H P L
  let F := M.loopFrame h H P L
  have hw : A.w s ∈ V := M.along_mem h z s
  have hz : M.H (z s) (A.w s) = 0 := M.along_eigen h z s
  obtain ⟨x,y,he⟩ := M.span (z s) H (P.distinct s) hw hz (A.unit s)
    (u := F.e s) (M.belongs h (z s)) (M.at_zero h (z s))
  change F.e s = x • A.w s + y • A.J (A.w s) at he
  have hn : ‖A.J (A.w s)‖ = 1 := (A.iso _).trans (A.unit s)
  have ho := F.orthogonal (A.w s)
  have h₁ : F.a s = x := by
    rw [Dynamics.Frame.a,he,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,A.unit,ho]
    ring
  have h₂ : F.b s = y := by
    rw [Dynamics.Frame.b,he,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,real_inner_comm (A.w s) _,ho]
    ring
  change F.e s = F.a s • A.w s + F.b s • A.J (A.w s)
  rw [h₁,h₂]
  exact he

theorem loop_connection (s : ℝ) :
    (M.basis h).connection (z s) (Braid.speed z s) = (M.loopFrame h H P L).berry s := by
  refine Section.connection_frame (M.loopFrame h H P L) (P.velocity s) ?_
    (pow_pos ((M.metric h).norm_pos B.area _) 2)
  exact Filter.Eventually.of_forall fun t ↦
    (smul_inv_smul₀ ((M.metric h).norm_pos B.area (z t)).ne' _).symm

end Medium
end Laughlin.Transport.Assembly
