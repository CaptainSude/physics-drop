import Laughlin.OneBody

/-! # The ordered, off-diagonal two-point density -/
noncomputable section
open MeasureTheory Finset Real
namespace Laughlin.Tracer.Plasma
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n N m : ℕ} {d : X → X → ℝ} {f : X → ℝ}

def conditioned (d : X → X → ℝ) (A : Fin m → X) (z : X) (x : Fin n → X) :=
  kernel d A (Fin.cons z x)

/-- For n+2 electrons. There are n+1 other electrons after a choice
of the first. The reference measure on each factor is (n+2)σ. -/
def second (μ : Measure X) (d : X → X → ℝ) (A : Fin m → X) (n : ℕ) (z y : X) :=
  ((n+1:ℕ):ℝ) / (n+2:ℕ) *
    (marginalize μ (conditioned d A z (n := n+1)) y / Z μ d (n+2) A)

variable (G : SphereArea μ d)
include G

omit [IsProbabilityMeasure μ] in
theorem conditioned_meas (n : ℕ) (A : Fin m → X) (z : X) :
    Measurable (conditioned d A z (n := n)) :=
  (measurable_kernel G (n+1) A).comp (meas_cons_fixed _)

theorem second_meas (A : Fin m → X) (n : ℕ) (z : X) :
    Measurable (second μ d A n z) :=
  measurable_const.mul
    ((measurable_marginalize (conditioned_meas G (n+1) A z)).div_const _)

theorem conditional_int (n : ℕ) (A : Fin m → X) (z : X) :
    Integrable (conditioned d A z) (configMeasure μ n) :=
  Integrable.of_bound (conditioned_meas G n A z).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ kernel_contraction G _ _)

theorem conditional_sum (n : ℕ) (A : Fin m → X) (z : X) (hf : Integrable f μ) :
    Integrable (fun x ↦ conditioned d A z x * ∑ i, f (x i)) (configMeasure μ n) := by
  apply Integrable.bdd_mul _ (conditioned_meas G n A z).aestronglyMeasurable
    ⟨1,fun x ↦ kernel_contraction G _ _⟩
  apply integrable_finset_sum
  intro i _
  exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hf

theorem conditional_marginal (A : Fin m → X) (n : ℕ) (z : X) (hf : Integrable f μ) :
    (∫ x, conditioned d A z x * ∑ i, f (x i) ∂configMeasure μ (n+1)) =
    Z μ d (n+2) A * ∫ y, second μ d A n z y * f y ∂volumeN μ (n+2) := by
  have hs : Six.Symmetric (conditioned d A z (n := n+1)) := conditional_symm G _ _ _
  have hb : ∀ x, ‖conditioned d A z (n := n+1) x‖ ≤ 1 := fun _ ↦ kernel_contraction G _ _
  rw [integrate_sum hs (conditioned_meas G _ A z) hb hf]
  have hp := (Z_pos G (n+2) A).ne'
  simp only [second,volumeN,integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    mul_assoc,div_mul_eq_mul_div,integral_const_mul,integral_div]
  have h : ((n+2:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

end Laughlin.Tracer.Plasma
