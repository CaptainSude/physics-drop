import Laughlin.StillBody

/-! # Coercivity on the full Hilbert space in a fixed chart -/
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

namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J (n+2) m)
  (h : V ≠ ⊥) (H : Single M.T K) (x : Config m)
open Tracer Real
variable {u : ℝ}

include H h in
theorem coercive (hn : 3 ≤ n+2) (hm : m ≤ n+2+2) (hx : Function.Injective x)
    (hu : active K 1 m u)
    (hs : Apart (fun a b ↦ √(n+2:ℕ)*d a b) u (M.C.point ∘ x))
    (w : E) : ∃ v, M.H x v = 0 ∧ ‖w-v‖^2 ≤ Dynamics.cost K m * ⟪w,M.H x w⟫ := by
  have hsep : Apart (fun a b ↦ √(n+2:ℕ)*d a b) (1*u) (M.C.point ∘ x) := by rwa [one_mul]
  let P := (M.fixed_stage h H x hn hm hx).data.apparatus
  have he := ((P.model hsep).estimate (A := 8) (M.electronic H x).one_le hu).mixed'
  let F := (M.electronic H x).survivors univ
  refine ⟨F.starProjection w,(M.null H x _).mpr (F.starProjection_apply_mem _),?_⟩
  rw [M.form H]
  simpa only [Dynamics.cost,card_univ,Fintype.card_fin] using (M.electronic H x).gap he w

end Medium
end Laughlin.Transport.Assembly
