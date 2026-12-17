import Laughlin.LiftPath

/-! # Solving the lab equation from the unpinned medium -/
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


open Braid Real
namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J (n+2) 2)
  (h : V ≠ ⊥) (H : Single M.T K) {b T : ℝ} (track : Track r b z v)

def motion (H : Single M.T K) (track : Track r b z v) := (M.path h H track).motion

theorem init : (M.motion h H track).w 0 = M.normal h (z 0) :=
  M.G.U.lift_initial (M.sectionPath h z)

/-- A direct specification of the observable in terms of the Hamiltonian,
its polynomial initial state, and the ordinary differential equation. -/
def measures (z : ℝ → Config 2) (T : ℝ) (x : ℂ) : Prop :=
  ∃ u : ℝ → E, u 0 = M.normal h (z 0) ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt u (-(T • J (M.H (z s) (u s)))) s) ∧
    x = overlap (M.normal h (z 0)) (J (M.normal h (z 0))) (u 1)

def amplitude (H : Single M.T K) (track : Track r b z v) (ht : 0 < T) :=
  let A := M.motion h H track
  overlap (A.w 0) (A.J (A.w 0)) ((A.evolution ht).u 1)

theorem measured (ht : 0 < T) : M.measures h z T (M.amplitude h H track ht) := by
  let A := M.motion h H track
  let U := A.evolution ht
  refine ⟨U.u,U.init.trans (M.init h H track),U.schrodinger,?_⟩
  rw [← M.init h H track]
  rfl

include H track in
theorem unique (ht : 0 < T) {x : ℂ} (hx : M.measures h z T x) :
    x = M.amplitude h H track ht := by
  obtain ⟨u,hi,hd,he⟩ := hx
  let A := M.motion h H track
  let U : A.Evolution T := ⟨ht,u,hi.trans (M.init h H track).symm,hd⟩
  have hu : u 1 = (A.evolution ht).u 1 :=
    A.solution_unique U (A.evolution ht) ⟨zero_le_one,le_rfl⟩
  rw [he,hu,← M.init h H track]
  rfl

variable [IsProbabilityMeasure ν]
def run (H : Single M.T K) (track : Track r b z v) (large : 3 ≤ n+2) (ht : 0 < T) :
    Run n z K T where
  E := E
  X := X
  Θ := Θ
  α := α
  μ := μ
  d := d
  ν := ν
  R := R
  B := B
  a := a
  A := M.motion h H track
  M := M
  single := H
  large := large
  start := M.mem h z 0
  state := (M.init h H track).symm
  energy _ := rfl
  evolution := (M.motion h H track).evolution ht

end Medium
end Laughlin.Transport.Assembly
