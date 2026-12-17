import Laughlin.LoopFrame
import Laughlin.LoopAngle

/-! # The driving bounds and dynamical error along a separated loop -/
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
open Set

def ApartAlong (d : X → X → ℝ) (C : Affine μ d) (N : ℕ) (z : ℝ → Config m) (u : ℝ) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, Tracer.Apart (fun a b ↦ √N*d a b) u (C.point ∘ z t)

variable (hn : 3 ≤ n+2) (hm : m ≤ n+2+2) (hu : active K 1 m u)
  (hs : ApartAlong d M.C (n+2) z u)

include hn hm hu hs in
theorem loop_bounds :
    (M.drive h H P L).Bounds (Dynamics.cost K m) (C*√(n+2:ℕ)) (C*(n+2:ℕ)) := by
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨?_,L.speed,L.accel,Dynamics.cost_nn ..,(norm_nonneg _).trans (L.speed 0 h₀),
    (norm_nonneg _).trans (L.accel 0 h₀)⟩
  intro s ht
  have G : Stage (M.drive h H P L) M H (z s) s :=
    ⟨hn,hm,P.distinct s,M.along_mem h z 0,rfl⟩
  let W := G.data.apparatus
  have he : Tracer.Apart (fun a b ↦ √(n+2:ℕ)*d a b) (1*u) (M.C.point ∘ z s) := by
    rw [one_mul]; exact hs s ht
  have hl := (W.model he).estimate (A := 8) (M.electronic H (z s)).one_le hu
  apply inverse_from_lab (H := M.H (z s)) hl (M.form H (z s))
  intro x hx
  exact (M.null H _ _).mpr (((M.electronic H _).energy_zero_iff ..).mp hx)

def overlapAt (ht : 0 < T) :=
  let U := M.drive h H P L
  overlap (U.w 0) (U.J (U.w 0)) ((U.evolution ht).u 1)

include hn hm hu hs in
theorem loop_error (ht : 0 < T) (hc : 0 ≤ C) :
    ‖M.overlapAt h H P L ht - Braid.phase (angle (M.loopFrame h H P L).berry)‖ ≤
      timeCost (Dynamics.cost K m) C * ((n+2:ℕ)/T) := by
  let A := M.drive h H P L
  let F := M.loopFrame h H P L
  rw [← F.holonomy (fun s _ ↦ M.loop_line h H P L s),overlapAt,overlap_sub]
  exact (overlap_le (A.unit 0) ((A.iso _).trans (A.unit 0)) (F.orthogonal _) _).trans
    (((A.evolution ht).adiabatic (M.loop_bounds h H P L hn hm hu hs)).trans
      (error_on_paths hc (by exact_mod_cast (show 1 ≤ n+2 by omega)) ht))

end Medium
end Laughlin.Transport.Assembly
