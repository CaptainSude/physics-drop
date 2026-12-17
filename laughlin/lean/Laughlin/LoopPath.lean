import Laughlin.LoopState

/-! # The differentiable reduced inverse along a general braid -/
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

include M in
omit [IsProbabilityMeasure μ] in
theorem complex_skew (x y : E) : ⟪J x,y⟫ = -⟪x,J y⟫ := by
  rw [M.star_action,M.star_action,M.G.U.skew]

include H P

theorem along_plane (s : ℝ) :
    Reduced.Plane V (M.H (z s)) (M.along h z s) (J (M.along h z s)) where
  symmetric := M.sym _
  stable := M.invariant _
  first := M.along_mem h z s
  second := M.stable _ (M.along_mem h z s)
  norm := M.along_norm h z s
  unit := by rw [M.star_action,M.G.U.norm_J,M.along_norm]
  orth := by
    have he := M.complex_skew (M.along h z s) (M.along h z s)
    rw [real_inner_comm (M.along h z s)] at he
    linarith only [he]
  zero := M.along_eigen h z s
  zero' := by rw [M.charge,M.along_eigen,map_zero]
  span _ hu hz := M.span _ H (P.distinct s)
    (M.along_mem h z s) (M.along_eigen h z s) (M.along_norm h z s) hu hz

include L in
theorem lifted : Reduced.Path V J (M.H ∘ z) (M.along h z) := by
  have hf := M.sectionArc_smooth h P
  refine ⟨L.once,L.twice,fun u ↦ by rw [M.star_action,M.G.U.norm_J],
    fun u ↦ by rw [M.star_action,M.star_action,M.G.U.square],M.complex_skew,
    fun t ↦ M.charge _,M.along_plane h H P,
    M.G.U.lift_smooth hf,M.G.U.lift_radial hf (fun t ↦ M.unit _ _),?_⟩
  intro s
  rw [M.star_action]
  exact M.G.U.lift_horizontal hf (fun t ↦ M.unit _ _) s

def drive := (M.lifted h H P L).motion

end Medium
end Laughlin.Transport.Assembly
