import Laughlin.AssemblyPair

/-! # The unpinned gap and the invariance of its nullspace -/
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
variable {m : ℕ} {p : Fin m → X} {r : ℝ}
namespace Fields
variable (T : Fields E B a k)

def energy (u : E) := ⟪u,T.interaction u⟫

variable [IsFiniteMeasure μ] (U : Flow S) (hu : U.J = T.J)
include hu

theorem integrated (y : X) (u : E) : T.energy (T.down y u) ≤ T.energy u := by
  let L (v : E) := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E v)
  have hi := T.pair_int U hu
  have h : (∫ x, L (T.down y u) (T.pair x) ∂μ) ≤ ∫ x, L u (T.pair x) ∂μ :=
    integral_mono ((L _).integrable_comp hi) ((L _).integrable_comp hi) (fun x ↦
      T.decrease U hu x y u)
  rw [(L _).integral_comp_comm hi,(L _).integral_comp_comm hi] at h
  simp only [energy,interaction,ContinuousLinearMap.smul_apply,real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left h (by
    unfold multiplicity; linarith only [Nat.cast_nonneg (α:=ℝ) k])

theorem preserve (bulk : ∀ u, defect F u ^ 2 ≤ 25 * T.energy u)
    (zero : ∀ v ∈ F, T.energy v = 0) (y : X) (u : E) (h : u ∈ F) : T.down y u ∈ F := by
  have he : T.energy (T.down y u) ≤ 0 := (T.integrated U hu y u).trans_eq (zero u h)
  have hz : defect F (T.down y u) = 0 := by
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith only [bulk (T.down y u),he]) (sq_nonneg _)
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

end Fields
end Laughlin.Transport.Orbital
