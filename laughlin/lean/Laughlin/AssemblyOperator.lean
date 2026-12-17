import Laughlin.SpectralSource

/-! # The instantaneous Hamiltonian and its kernel -/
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
variable [IsProbabilityMeasure μ] (M : Medium α B a V J n m)
variable (h : Single M.T K) (x : Config m)

def O (z : ℂ) := M.T.pin (M.C.point z)
def H := M.T.interaction + ∑ i, M.O (x i)

def electronic := M.G.electronic h (M.C.point ∘ x)

theorem form (w : E) : ⟪w,M.H x w⟫ = (M.electronic h x).energy univ w := by
  rw [H,ContinuousLinearMap.add_apply,inner_add_right,
    ContinuousLinearMap.sum_apply,_root_.inner_sum,Electronic.energy]
  change M.T.energy w + _ = M.T.energy w + _
  congr 1
  exact sum_congr rfl fun i _ ↦ M.T.pin_form (M.C.point (x i)) w

theorem sym : Herm (M.H x) := by
  have he := M.T.symmetric M.G.free (M.C.point ∘ x)
  rw [M.G.unpinned] at he
  exact he

theorem zero (w : E) : ⟪w,M.H x w⟫ = 0 ↔ w ∈ (M.electronic h x).survivors univ := by
  rw [M.form h x,Electronic.energy_zero_iff]

theorem null (w : E) : M.H x w = 0 ↔ w ∈ (M.electronic h x).survivors univ := by
  refine ⟨fun hw ↦ (M.zero h x w).mp (by rw [hw,inner_zero_right]),fun hw ↦ ?_⟩
  have he : M.T.interaction w = 0 := hw.1
  have hg (i) : M.O (x i) w = 0 := by
    have hz : M.T.down (M.C.point (x i)) w = 0 := hw.2 i (mem_univ i)
    rw [O,Fields.pin,ContinuousLinearMap.mul_apply,hz,map_zero]
  rw [H,ContinuousLinearMap.add_apply,he,zero_add,ContinuousLinearMap.sum_apply]
  exact sum_eq_zero fun i _ ↦ hg i

theorem invariant (w) (hw : w ∈ V) : M.H x w ∈ V := by
  rw [H,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
  exact V.add_mem (M.Q.invariant M.G w hw)
    (V.sum_mem fun i _ ↦ M.Q.number (M.C.point (x i)) _ _ hw)

theorem conserved (w) (hw : w ∈ V) : ((M.electronic h x).survivors univ).starProjection w ∈ V :=
  Assembly.kernel (M.H x) (M.sym x) (M.null h x) (fun _ ↦ (M.zero h x _).mp)
    (M.invariant x) w hw

end Medium
end Laughlin.Transport.Assembly
