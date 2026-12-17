import Laughlin.AssemblyStage

/-! # One microscopic input supplies the pinned experiment at a fixed time -/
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

variable [IsProbabilityMeasure μ] {M : Medium α B a A.V A.J (n+2) m}
  {h : Single M.T K} {x : Config m}

namespace Stage
variable (P : Stage A M h x t)

def data (P : Stage A M h x t) :
    Orbital.Data E α (Diagonal.labels (M.H x)) B a (M.C.point ∘ x) (n+2) K where
  large := P.large
  count := P.count
  T := M.T
  M := M.electronic h x
  free := M.G.free
  pinned := M.spectrum h x
  U := M.G.U
  V := M.flow h x
  hu := M.G.hu
  hv := rfl
  unpinned := M.G.unpinned
  form w := by rw [M.G.unpinned]; rfl
  total w := by rw [M.resolve,M.form]
  identify _ := rfl
  sector := P.line.sector
  stable w hw := by
    have he : M.T.J w = A.J w := congrArg (fun J : Op E ↦ J w) M.imaginary.symm
    rw [he]
    exact M.stable _ hw
  number := M.Q.number
  imaginary := congrArg (fun J : Op E ↦ J (A.w t)) M.imaginary

theorem measurement : Evaluation P.data.apparatus :=
  M.W.measurement M.Z M.G M.D rfl P.data.apparatus (fun _ ↦ rfl)
    ((injection B.area M.C).comp P.distinct)
    P.ground.1 ((M.Q.sector _).mp P.line.mem) (fun i ↦ P.ground.2 i (mem_univ _))

theorem body [IsProbabilityMeasure ν] : Body P.data.apparatus B :=
  (P.data.model M.L B.full fun o s Q ↦
    ⟨P.data.representation (M.rotate o s Q).some⟩).body P.measurement

end Stage
end Laughlin.Transport.Assembly
