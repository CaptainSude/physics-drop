import Laughlin.AssemblyBulk

/-! # One free Hamiltonian for all pin configurations -/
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

def Fields.null (T : Fields E B a k) := LinearMap.ker T.interaction.toLinearMap

/-- The free spectral data. The energy, kernel and fields in the gap
estimate are fixed by the coherent pair integral. -/
structure Bulk (T : Fields E B a k) (α : Type*) [Fintype α] [Zero α] where
  free : Resolution α T.energy T.null
  U : Flow free
  hu : U.J = T.J
  unpinned : hamiltonian free = T.interaction
  bound : ∀ u, defect T.null u ^ 2 ≤ 25 * T.energy u

structure Single (T : Fields E B a k) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  single : ∀ x u, u ∈ T.null →
    defect (T.null ⊓ LinearMap.ker (T.down x).toLinearMap) u ≤ K * ‖T.down x u‖

namespace Bulk
variable (F : Bulk T α)

omit [FiniteDimensional ℝ E] in
theorem zero (T : Fields E B a k) (u) (hu : u ∈ T.null) : T.energy u = 0 := by
  have h : T.interaction u = 0 := hu
  rw [Fields.energy,h,inner_zero_right]

def electronic [IsFiniteMeasure μ] (F : Bulk T α) (h : Single T K)
    (p : Fin m → X) : Electronic E (Fin m) K where
  Z := T.null
  H := T.energy
  C i := (T.down (p i)).toLinearMap
  create i := (T.up (p i)).toLinearMap
  bulk := F.bound
  zero := zero T
  contraction i := T.contraction F.U F.hu (p i)
  adj i := T.conjugate (p i)
  car i j := T.reverse (p i) (p j)
  preserve i := T.preserve F.U F.hu F.bound (zero T) (p i)
  one_le := h.one_le
  single i := h.single (p i)

end Bulk
end Laughlin.Transport.Orbital
