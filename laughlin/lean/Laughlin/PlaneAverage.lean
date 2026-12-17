import Laughlin.PlanePrecision

/-! # Recovering a density from a bounded count -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

/-- The measure is the product of normalized ball measures. The function is
the factorial density on that product of balls. The last field is the
ordinary first-derivative bound on the initial smoothing radius. -/
structure Average (P : Precision) (a b : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  value : Ω → ℝ
  measurable : Measurable value
  read : (∫ z, value z ∂μ) = b
  bounded : ∀ z, |value z| ≤ 1
  point : |a| ≤ 1
  osc : ∀ z, |value z-a| ≤ P.B * P.e 64

attribute [local instance] Average.meas Average.prob
namespace Average
variable (T : Average P a b)
include T

theorem bound : |b| ≤ 1 := T.read ▸ Swap.expectation T.μ T.bounded

theorem error : |a-b| ≤ P.e 63 := by
  have he := Swap.mean_difference
    (Integrable.of_bound (μ := T.μ) (f := T.value) (by exact T.measurable.aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact T.bounded x))
    (integrable_const a) T.osc
  rw [T.read,P.pay 63,integral_const,show T.μ.real Set.univ = 1 by simp [Measure.real],
    one_smul,abs_sub_comm] at he
  exact he

theorem product (U : Average P x y) : |a*x-b*y| ≤ P.e 62 := by
  rw [show a*x-b*y = (a-b)*x + b*(x-y) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) U.point).trans T.error)
    ((mul_le_of_le_one_left (abs_nonneg _) T.bound).trans U.error)).trans (P.two 62)

theorem across (U : Average P x y) (h : |b-y| ≤ P.e 63) : |a-x| ≤ P.e 61 := by
  apply (abs_sub_le _ b _).trans
  have he := (abs_sub_le b y x).trans (add_le_add h
    (show |y-x| ≤ P.e 63 from (abs_sub_comm _ _).trans_le U.error))
  exact (add_le_add (T.error.trans (P.weaker (by decide : 62 ≤ 63)))
    (he.trans (P.two 62))).trans (P.two 61)

end Average
end Laughlin.Plane

