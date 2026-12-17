import Laughlin.AssemblyGrading

/-! # The unpinned spinor representation acts in every pinned system -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
variable {β : Type*} [Fintype β] [Zero β] {o : X} {t : ℝ} {Q : Rotor t}

/-- The action on a single spin orbital, without a choice of phase
away from the reference time. -/
structure Rotation (T : Fields E B a k) (o : X) {t : ℝ} (Q : Rotor t) where
  Y : ℝ → (E ≃ₗᵢ[ℝ] E)
  initial : ∀ y, Y t y = y
  smooth : ∀ y, DifferentiableAt ℝ (fun u ↦ Y u y) t
  bulk : ∀ u y, Y u (T.interaction y) = T.interaction (Y u y)
  carries : ∀ u x z, Q.carries B o u x z → ∃ r, ∀ y,
    Y u (T.down z y) = cos r • T.down x (Y u y) + sin r • T.J (T.down x (Y u y))

def Data.representation (G : Data E α β B a p n K) (Y : Rotation G.T o Q) :
    Column.Representation G.apparatus B o Q where
  Y := Y.Y
  initial := Y.initial
  smooth := Y.smooth
  bulk u y := by
    change Y.Y u (hamiltonian G.free y) = hamiltonian G.free (Y.Y u y)
    rw [G.unpinned,Y.bulk]
  orbital u x z h := by
    obtain ⟨r,hr⟩ := Y.carries u x z h
    refine ⟨r,fun y ↦ ?_⟩
    change Y.Y u (G.T.down z y) = G.V.R r (G.T.down x (Y.Y u y))
    rw [G.V.apply_R,G.hv,hr]

end Laughlin.Transport.Orbital
