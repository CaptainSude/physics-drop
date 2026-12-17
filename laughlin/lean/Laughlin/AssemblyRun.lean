import Laughlin.AssemblyFiber

/-! # Circular drive from the unpinned representation and evolution -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics Braid Filter Real
open scoped RealInnerProductSpace Topology

/-- The number of electrons is n+2. This input makes no reference to a
pinned spectral decomposition or a choice of spatial density. -/
structure Run (n : ℕ) (z : ℝ → Config 2) (K T : ℝ) where
  E : Type
  X : Type
  Θ : Type
  α : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [fin : Fintype α]
  [zero : Zero α]
  [measX : MeasurableSpace X]
  [measΘ : MeasurableSpace Θ]
  μ : Measure X
  d : X → X → ℝ
  ν : Measure Θ
  [probX : IsProbabilityMeasure μ]
  [probΘ : IsProbabilityMeasure ν]
  R : Angle ν
  B : Axes μ d R
  a : X
  A : Motion E
  M : Medium α B a A.V A.J (n+2) 2
  single : Single M.T K
  large : 3 ≤ n+2
  start : A.w 0 ∈ A.V
  state : (M.basis (occupied start)).framePoint (z 0) = A.w 0
  energy : ∀ u, A.H u = M.H (z u)
  evolution : A.Evolution T

attribute [local instance] Run.normed Run.inner Run.finite Run.fin Run.zero
  Run.measX Run.measΘ Run.probX Run.probΘ

namespace Run
variable {n : ℕ} {z v : ℝ → Config 2} {K T r b : ℝ}
  (U : Run n z K T)

def amplitude := overlap (U.A.w 0) (U.A.J (U.A.w 0)) (U.evolution.u 1)

def experiment (track : Track r b z v) : Experiment n z K T :=
  realize U.M U.single U.large track U.start U.state U.energy U.evolution

theorem readout (track : Track r b z v) : (U.experiment track).amplitude = U.amplitude := rfl

end Run
end Laughlin.Transport.Assembly
