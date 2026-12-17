import Laughlin.AssemblyData

/-! # The time-dependent apparatus uses the same representation throughout -/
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
open Braid
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {M : Medium α B a A.V A.J (n+2) 2} {h : Single M.T K} {x : Config 2} {b T : ℝ}

def Stage.fiber (P : Stage A M h x t) :
    Fiber B M.C A (M.basis (occupied P.start)) M.T.interaction M.O x K t where
  α := α
  β := Diagonal.labels (M.H x)
  I := Label X
  P := P.data.apparatus
  body := P.body
  free := M.G.unpinned
  form _ := rfl
  pins _ := rfl
  positions := rfl
  sector := rfl
  state := rfl
  imaginary := M.imaginary.symm
  convention := ⟨P.line.scale,read_mem _ _⟩

def realize (M : Medium α B a A.V A.J (n+2) 2) (h : Single M.T K)
    (large : 3 ≤ n+2) (track : Track r b z v)
    (hw : A.w 0 ∈ A.V) (init : (M.basis (occupied hw)).framePoint (z 0) = A.w 0)
    (energy : ∀ u, A.H u = M.H (z u)) (evolution : A.Evolution T) :
    Experiment n z K T where
  E := E
  X := X
  Θ := Θ
  μ := μ
  d := d
  ν := ν
  R := R
  B := B
  C := M.C
  oriented := ⟨a,M.oriented⟩
  A := A
  S := M.basis (occupied hw)
  U := M.metric _
  initial := init
  evolution := evolution
  H := M.T.interaction
  O := M.O
  spin := M.L.spin M.G.U M.G.hu M.C M.oriented
  energy := energy
  atTime u _ :=
    (show Stage A M h (z u) u from ⟨large,by omega,track.distinct u,hw,energy u⟩).fiber

end Laughlin.Transport.Assembly
