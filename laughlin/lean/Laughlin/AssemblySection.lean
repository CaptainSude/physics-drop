import Laughlin.AssemblyMedium

/-! # A canonical polynomial section and its metric -/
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
variable (h : V ≠ ⊥)

theorem initial (M : Medium α B a V J n m) (h : V ≠ ⊥) : M.W.initial := by
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact M.W.create_vacuum M.G.forget hw hn

def basis (M : Medium α B a V J n m) (h : V ≠ ⊥) : Section V J n m where
  read := M.eval
  faithful := M.faithful
  stable w := M.stable w w.property
  imaginary := M.phase
  f p := (M.W.section_exists M.D M.G.forget M.Z (M.initial h) le_rfl p).choose
  section_eq p := (M.W.section_exists M.D M.G.forget M.Z (M.initial h) le_rfl p).choose_spec

def metric : Chart.Isometry M.C (M.basis h) where
  c := units (flux n m) n
  pos := units_pos _ _
  norm w := (M.norm w).symm

theorem raw (w : E) (hw : w ∈ V) :
    Assembly.read (M.basis h) 1 w = (evaluate M.L M.columns M.W.f w : Config n → ℂ) := by
  funext y
  change Assembly.read (M.basis h) 1 (↑(⟨w,hw⟩ : V):E) y = _
  rw [read_mem,one_mul]
  rfl

theorem oriented (z : ℂ) : represents B a (M.C.point z) (first z) (z*first z) :=
  orientation M.D a z

end Medium
end Laughlin.Transport.Assembly
