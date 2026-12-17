import Laughlin.RowParseval

/-! # Equality of zero spaces and transfer of the unpinned bulk gap -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem null_of_rows (w : Space (k+2+1)) (hw : w ∈ Z (k+2)) :
    w ∈ (system B o k).null := by
  let T := system B o k
  let φ := ContinuousLinearMap.apply ℝ (Space (k+2+1)) w
  have hp (x : X) : T.lower x (T.down x w) = 0 := by
    rw [lower_value,down_apply,pair_coordinates]
    exact sum_eq_zero fun b _ ↦ by rw [(mem_Z w).mp hw _ (index_range k b),smul_zero]
  have he : ∀ᵐ x ∂μ, φ (T.pair x) = 0 := by
    apply Filter.Eventually.of_forall
    intro x
    change T.pair x w = 0
    rw [Fields.pair,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,hp,map_zero,map_zero]
  have hi := φ.integral_comp_comm (pair_integrable B o k)
  rw [integral_eq_zero_of_ae he] at hi
  change T.interaction w = 0
  rw [Fields.interaction,ContinuousLinearMap.smul_apply]
  exact (congrArg (fun x ↦ Transport.multiplicity k • x) hi.symm).trans (smul_zero _)

theorem null : (system B o k).null = Z (k+2) := by
  ext w
  refine ⟨fun hw ↦ (zero_energy w).mp ?_,null_of_rows B o k w⟩
  rw [← energy B o k]
  exact Bulk.zero _ _ hw

theorem unpinned (g : Gap (k+2)) (w : Space (k+2+1)) :
    defect (system B o k).null w ^ 2 ≤ 25 * (system B o k).energy w := by
  rw [null,energy]
  exact g w

end Laughlin.Occupied
