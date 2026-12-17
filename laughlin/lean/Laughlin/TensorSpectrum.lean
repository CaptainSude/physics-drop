import Laughlin.TensorNumber

/-! # Pinning the common electronic Hamiltonian -/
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

private theorem herm (S : Resolution α H F) : Herm (hamiltonian S) := by
  intro u v
  simp only [ham_apply,Resolution.generator,_root_.inner_sum,sum_inner,real_inner_smul_right,
    real_inner_smul_left,S.sym]

omit [FiniteDimensional ℝ E] in
private theorem equal_forms (h : Herm A) (g : Herm D)
    (he : ∀ u, ⟪u,A u⟫ = ⟪u,D u⟫) : A = D := by
  ext v
  apply ext_inner_left ℝ
  intro u
  have hh := he (u+v)
  simp only [map_add,inner_add_left,inner_add_right] at hh
  linarith only [hh,he u,he v,h u v,g u v,real_inner_comm v (A u),
    real_inner_comm v (D u)]

namespace Fields
variable {m : ℕ} {p : Fin m → X} {K : ℝ} (T : Fields E B a k)

theorem symmetric (S : Resolution α H F) (p : Fin m → X) :
    Herm (hamiltonian S + ∑ i, T.pin (p i)) := by
  intro u v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    inner_add_right,inner_add_left,sum_inner,_root_.inner_sum,herm S u v]
  congr 1
  exact sum_congr rfl fun i _ ↦ by
    rw [T.adjoint,real_inner_comm v (T.pin _ _),T.adjoint,real_inner_comm]

variable {β : Type*} [Fintype β] [Zero β] {M : Electronic E (Fin m) K}

theorem combined (S : Resolution α M.H M.Z)
    (L : Resolution β (M.energy univ) (M.survivors univ))
    (hS : ∀ u, ⟪u,hamiltonian S u⟫ = M.H u)
    (hL : ∀ u, ⟪u,hamiltonian L u⟫ = M.energy univ u)
    (h : ∀ i, T.down (p i) = Transport.lower M i) :
    hamiltonian L = hamiltonian S + ∑ i, T.pin (p i) := by
  apply equal_forms (herm L) (T.symmetric S p)
  intro u
  rw [hL,Electronic.energy,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    inner_add_right,hS,_root_.inner_sum]
  simp only [T.pin_form,h,Transport.lower]
  rfl

end Fields
end Laughlin.Transport.Orbital
