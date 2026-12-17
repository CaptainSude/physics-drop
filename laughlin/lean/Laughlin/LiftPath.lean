import Laughlin.LiftState

/-! # No choice of an instantaneous eigensystem is needed to define the motion -/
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

include M
omit [IsProbabilityMeasure μ] in
theorem j (u : E) : J u = M.G.U.J u := congrArg (fun D : Op E ↦ D u) M.same.symm

omit [IsProbabilityMeasure μ] in
theorem iso (u : E) : ‖J u‖ = ‖u‖ := by rw [M.j,M.G.U.norm_J]

omit [IsProbabilityMeasure μ] in
theorem square (u : E) : J (J u) = -u := by rw [M.j,M.j,M.G.U.square]

omit [IsProbabilityMeasure μ] in
theorem skew (u w : E) : ⟪J u,w⟫ = -⟪u,J w⟫ := by rw [M.j,M.j,M.G.U.skew]

include H track
theorem plane (s : ℝ) :
    Reduced.Plane V (M.H (z s)) (M.horizontal h z s) (J (M.horizontal h z s)) where
  symmetric := M.sym _
  stable := M.invariant _
  first := M.mem h z s
  second := M.stable _ (M.mem h z s)
  norm := M.horizontal_norm h z s
  unit := (M.iso _).trans (M.horizontal_norm h z s)
  orth := by
    have he := M.skew (M.horizontal h z s) (M.horizontal h z s)
    rw [real_inner_comm (M.horizontal h z s)] at he
    linarith only [he]
  zero := M.eigen h z s
  zero' := by rw [M.charge,M.eigen,map_zero]
  span _ hu hz := M.span _ H (track.distinct s)
    (M.mem h z s) (M.eigen h z s) (M.horizontal_norm h z s) hu hz

theorem path : Reduced.Path V J (M.H ∘ z) (M.horizontal h z) := by
  have hd := (M.L.spin M.G.U M.G.hu M.C M.oriented).two track.circular M.T.interaction
  have hf := M.smooth h track
  refine ⟨hd.once,hd.twice,M.iso,M.square,M.skew,fun t ↦ M.charge _,M.plane h H track,
    M.G.U.lift_smooth hf,M.G.U.lift_radial hf (fun t ↦ M.unit _ _),?_⟩
  intro s
  rw [M.j]
  exact M.G.U.lift_horizontal hf (fun t ↦ M.unit _ _) s

end Medium
end Laughlin.Transport.Assembly
