import Laughlin.DenseCauchy

/-! # The part of the conditional field coming from distant sources -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

open Metric
variable {H : ℂ → ℂ} {M : ℝ}

namespace Ward.Cloud
variable {T : Cloud P μ} {S : Set ℂ}

def retained (T : Cloud P μ) (S : Set ℂ) (z : ℂ) :=
  (T.a:ℂ)*T.K z + field (μ.restrict S) z T.cov

theorem retained_diff (hs : MeasurableSet S) (h : ∀ y ∈ S, 2 ≤ dist z y)
    (hk : DifferentiableAt ℂ T.K z) : DifferentiableAt ℂ (T.retained S) z :=
  (hk.const_mul _).add (Field.regular T.integrable.integrableOn
    (fun y ↦ (T.finite y).integrableOn)
    ((ae_restrict_iff' hs).mpr (Eventually.of_forall h)))

theorem price (hs : MeasurableSet S) (h : ∀ y ∈ S, 2 ≤ dist z y)
    (hk : ‖T.K z‖ ≤ P.B) : ‖T.retained S z‖ ≤ P.B^2 := by
  have ht : ∀ᵐ y ∂μ.restrict S, 1 ≤ dist z y :=
    (ae_restrict_iff' hs).mpr (Eventually.of_forall fun y hy ↦ by linarith only [h y hy])
  have hh := (Field.bound T.integrable.integrableOn ht).trans
    ((setIntegral_le_integral T.integrable.abs (Eventually.of_forall (fun _ ↦ abs_nonneg _))).trans
      T.total)
  have hi : ‖(T.a:ℂ)*T.K z‖ ≤ P.B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) T.bound).trans hk
  apply (norm_add_le ..).trans
  nlinarith only [hi,hh,P.high]

theorem discarded {R : Reader P} (hs : MeasurableSet S)
    (h : ∀ y ∉ S, Nonempty (R.scan T.a (T.ρ y) (T.χ y))) (z) :
    Tiny P 13 (T.response z - T.retained S z) := by
  have hi : T.response z - T.retained S z = field μ z (Sᶜ.indicator T.cov) := by
    unfold response retained field
    rw [add_sub_add_left_eq_sub,← integral_add_compl hs (T.finite z),add_sub_cancel_left]
    rw [← integral_indicator hs.compl]
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    by_cases he : y ∈ Sᶜ <;> simp [he]
  have ht : Integrable (Sᶜ.indicator T.cov) μ := T.integrable.indicator hs.compl
  have hu (y) : |Sᶜ.indicator T.cov y| ≤ |T.cov y| := by
    by_cases hy : y ∈ Sᶜ <;> simp [hy]
  have hk : FiniteAt μ z (Sᶜ.indicator T.cov) := by
    have he : (fun y ↦ Complex.ofReal (Sᶜ.indicator T.cov y)*kernel z y) =
        Sᶜ.indicator (fun y ↦ (T.cov y:ℂ)*kernel z y) := by
      funext y; by_cases hy : y ∈ Sᶜ <;> simp [hy]
    rw [FiniteAt,he]
    exact (T.finite z).indicator hs.compl
  rw [hi]
  apply small_field T.area ht hk
  · exact (integral_mono ht.abs T.integrable.abs hu).trans
      (T.total.trans (by nlinarith only [P.high]))
  intro y
  by_cases hy : y ∈ Sᶜ
  · rw [Set.indicator_of_mem hy]
    exact (R.close (h y hy).some).trans (P.weaker (by decide))
  rw [Set.indicator_of_notMem hy,abs_zero]
  exact (P.positive _).le

end Ward.Cloud
end Laughlin.Plane
