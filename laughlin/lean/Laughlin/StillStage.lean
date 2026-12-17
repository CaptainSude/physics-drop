import Laughlin.LiftPath
import Laughlin.AssemblyData
import Laughlin.Cells

/-! # A fixed configuration viewed as a stationary experiment -/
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

omit [IsProbabilityMeasure μ] in
theorem star_action (u : E) : J u = M.G.U.J u :=
  congrArg (fun F : Op E ↦ F u) (M.imaginary.trans M.G.hu.symm)

def fixed : Motion E where
  V := V
  J := J
  iso u := by rw [M.star_action,M.G.U.norm_J]
  square u := by rw [M.star_action,M.star_action,M.G.U.square]
  H := fun _ ↦ M.H x
  dH := fun _ ↦ 0
  ddH := fun _ ↦ 0
  comm _ := M.charge x
  skew _ y := by
    have he : ⟪J y,M.H x y⟫ = -⟪y,J (M.H x y)⟫ := by rw [M.star_action,M.star_action,M.G.U.skew]
    rw [M.sym,M.charge,real_inner_comm y] at he
    linarith only [he]
  w := fun _ ↦ M.normal h x
  dw := fun _ ↦ 0
  ddw := fun _ ↦ 0
  h := fun _ ↦ 0
  dh := fun _ ↦ 0
  d₁ t := hasDerivAt_const t _
  d₂ t := hasDerivAt_const t _
  d₃ t := hasDerivAt_const t _
  d₄ t := hasDerivAt_const t _
  d₅ t := hasDerivAt_const t _
  ground _ := M.at_zero h x
  reduced _ := map_zero _
  unit _ := M.unit h x
  parallel _ := inner_zero_right _
  parallelI _ := inner_zero_right _
  perp _ := inner_zero_right _
  perpI _ := inner_zero_right _
  mem _ := ⟨V.zero_mem,V.zero_mem,V.zero_mem,V.zero_mem⟩

theorem fixed_stage (hn : 3 ≤ n+2) (hm : m ≤ n+2+2) (hx : Function.Injective x) :
    Stage (M.fixed h x) M H x 0 :=
  ⟨hn,hm,hx,M.belongs h x,rfl⟩

end Medium
end Laughlin.Transport.Assembly
