import Laughlin.VacantProject

/-! # Projecting out a coherent orbital costs at most four times its occupation -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open scoped RealInnerProductSpace
variable {E α I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {H : E → ℝ} {F : Submodule ℝ E}
  {S : Resolution α H F} {U : Flow S} {A D : Op E}
variable {m n : ℕ} {p : Fin m → X} {K : ℝ} {T : Fields E B a k}
open Tracer
namespace Vacancy
variable (T : Fields E B a k) (L : Encoding T (k+2)) (G : Bulk T α)
  {u w : E}
variable [IsProbabilityMeasure μ]
include G L

theorem energy_bound (x : X) (hu : u ∈ T.null) :
    T.energy (empty T x u) ≤ 4 * ‖T.down x u‖^2 := by
  let w := empty T x u
  let A := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E w)
  have hi := T.pair_int G.U G.hu
  have he : (∫ y, A (T.pair y) ∂μ) ≤ ∫ y, bill B k x y * ‖T.down x u‖^2 ∂μ := by
    refine integral_mono_ae (A.integrable_comp hi) ((finite B k x).mul_const _) ?_
    filter_upwards [G.forget.ae hu] with y hy
    exact local_bound T L x y hy
  rw [A.integral_comp_comm hi,integral_mul_const,mean] at he
  have hm : 0 < multiplicity k := by unfold multiplicity; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  rw [Fields.energy,Fields.interaction,ContinuousLinearMap.smul_apply,real_inner_smul_right]
  apply (mul_le_mul_of_nonneg_left he hm.le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [multiplicity,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only

end Vacancy
end Laughlin.Transport.Orbital
