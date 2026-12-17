import Laughlin.StillStage
import Laughlin.Cells

/-! # The static specimen for any distinct configuration in one chart -/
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

def specimen [IsProbabilityMeasure ν]
    (hn : 3 ≤ n+2) (hm : m ≤ n+2+2) (hx : Function.Injective x) :
    Specimen B (M.C.point ∘ x) n K where
  E := E
  α := α
  β := Diagonal.labels (M.H x)
  I := Label X
  P := (M.fixed_stage h H x hn hm hx).data.apparatus
  body := (M.fixed_stage h H x hn hm hx).body

end Medium
end Laughlin.Transport.Assembly
