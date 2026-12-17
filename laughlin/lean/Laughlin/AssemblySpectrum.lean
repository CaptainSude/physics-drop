import Laughlin.AssemblyOperator

/-! # Constructing the pinned spectral resolution at each configuration -/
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

omit [IsProbabilityMeasure μ] in
theorem commuting (M : Medium α B a V J n m) (w) :
    M.T.interaction (M.T.J w) = M.T.J (M.T.interaction w) := by
  rw [← M.G.hu,← M.G.unpinned,ham_apply,ham_apply,Resolution.generator,Resolution.generator,
    map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_smul,M.G.U.complex]

theorem pin_complex (z : ℂ) (w : E) : M.O z (M.T.J w) = M.T.J (M.O z w) := by
  have he (i : Label X) (v : E) : M.T.f i (M.T.J v) = M.T.J (M.T.f i v) :=
    congrArg (fun D : Op E ↦ D v) (M.T.complex i).symm
  rw [O,Fields.pin,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,Fields.down,
    Fields.up,he,he]

theorem comm (w) : M.H x (M.T.J w) = M.T.J (M.H x w) := by
  simp only [H,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,map_add,map_sum,
    M.commuting,M.pin_complex]

theorem charge (w) : M.H x (J w) = J (M.H x w) := by
  have he (v) : J v = M.T.J v := congrArg (fun D : Op E ↦ D v) M.imaginary
  rw [he,he,M.comm]

def spectrum :=
  Diagonal.source (M.sym x) (M.null h x) (M.form h x)

def flow : Flow (M.spectrum h x) :=
  Diagonal.flow (M.sym x) (M.null h x) (M.form h x) M.T.J
    (by rw [← M.G.hu]; exact M.G.U.square)
    (by rw [← M.G.hu]; exact M.G.U.unitary) (M.comm x)

theorem resolve : hamiltonian (M.spectrum h x) = M.H x :=
  Diagonal.operator (M.sym x) (M.null h x) (M.form h x)

end Medium
end Laughlin.Transport.Assembly
