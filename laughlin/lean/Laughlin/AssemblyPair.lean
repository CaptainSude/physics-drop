import Laughlin.AssemblySector

/-! # Removing one particle cannot increase the coherent pair energy -/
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

omit [FiniteDimensional ℝ E] in
theorem reverse (x y : X) (v : E) : T.down x (T.down y v) = - T.down y (T.down x v) := by
  apply eq_neg_of_add_eq_zero_left
  exact congrArg (fun D : Op E ↦ D v) (T.anti x y)

omit [FiniteDimensional ℝ E] in
theorem commute (x y : X) (v : E) :
    T.lower x (T.down x (T.down y v)) = T.down y (T.lower x (T.down x v)) := by
  have h : plus (T.lower x) (T.down y) = 0 := by
    rw [lower,down,T.car]
    simp [atPoint,Label.car]
  have he : T.lower x (T.down y (T.down x v)) + T.down y (T.lower x (T.down x v)) = 0 :=
    congrArg (fun D : Op E ↦ D (T.down x v)) h
  rw [T.reverse x y v,map_neg,eq_neg_of_add_eq_zero_left he,neg_neg]

omit [FiniteDimensional ℝ E] in
theorem pair_form (x : X) (u : E) :
    ⟪u,T.pair x u⟫ = ‖T.lower x (T.down x u)‖^2 := by
  have h (v w) : ⟪T.lower x v,w⟫ = ⟪v,T.raise x w⟫ := T.adj (atPoint false true x) _ _
  rw [pair,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← T.conjugate,← h,real_inner_self_eq_norm_sq]

variable (U : Flow S) (hu : U.J = T.J)
include hu

theorem contraction (y : X) (u : E) : ‖T.down y u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using (T.down y).le_of_opNorm_le
    (T.bounded U hu (atPoint false false y)) u

theorem decrease (x y : X) (u : E) :
    ⟪T.down y u,T.pair x (T.down y u)⟫ ≤ ⟪u,T.pair x u⟫ := by
  rw [T.pair_form,T.pair_form,T.commute]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.contraction U hu _ _) _

theorem pair_int [IsFiniteMeasure μ] : Integrable T.pair μ := by
  refine .of_bound T.pair_meas.aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
  exact (T.local_term (fun _ : Fin 0 ↦ x) (.inl x)).norm (fun i _ ↦ T.bounded U hu i)

end Fields
end Laughlin.Transport.Orbital
