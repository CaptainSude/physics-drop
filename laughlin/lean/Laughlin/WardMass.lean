import Laughlin.WardField

/-! # An integral estimate without a Gaussian tail assumption

Cut the field at a very large radius. On the exterior, the total
masses of the ordered factorial densities already suffice.
-/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

structure Mass (P : Precision) (μ : Measure ℂ) (f : ℂ → ℝ) : Prop where
  finite : Integrable f μ
  total : (∫ y, |f y| ∂μ) ≤ P.B

structure Area (P : Precision) (μ : Measure ℂ) : Prop where
  finite : ∀ z, IntegrableOn (fun y ↦ ‖kernel z y‖) (Metric.ball z (P.B^16)) μ
  mass : ∀ z, (∫ y in Metric.ball z (P.B^16), ‖kernel z y‖ ∂μ) ≤ P.B^33

namespace Mass
theorem scale (H : Mass P μ f) (ha : |a| ≤ 1) : Mass P μ (fun y ↦ a*f y) := by
  refine ⟨H.finite.const_mul a,?_⟩
  simp only [abs_mul,integral_const_mul]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ ↦ abs_nonneg _) ha).trans H.total

theorem sub (H : Mass P μ f) (J : Mass P μ g₀) :
    (∫ y, |f y-g₀ y| ∂μ) ≤ P.B+P.B := by
  apply (integral_mono (H.finite.sub J.finite).abs (H.finite.abs.add J.finite.abs)
    (fun y ↦ abs_sub ..)).trans
  simp only [Pi.add_apply,integral_add H.finite.abs J.finite.abs]
  exact add_le_add H.total J.total

end Mass

theorem small_field (V : Area P μ) (hm : Integrable f μ) (hk : FiniteAt μ z f)
    (ht : (∫ y, |f y| ∂μ) ≤ P.B^2)
    (he : ∀ y, |f y| ≤ P.e 59) : Tiny P 13 (field μ z f) := by
  let S := Metric.ball z (P.B^16)
  have hs : MeasurableSet S := measurableSet_ball
  have h₁ : Tiny P 14 (∫ y in S, (f y:ℂ)*kernel z y ∂μ) := by
    have hb (y) : ‖(f y:ℂ)*kernel z y‖ ≤ ‖kernel z y‖ * P.e 47 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_left ((he y).trans (P.weaker (by decide))) (norm_nonneg _)
    apply (norm_integral_le_of_norm_le ((V.finite z).mul_const (P.e 47))
      (Eventually.of_forall hb)).trans
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (V.mass z) (P.positive _).le).trans_eq (P.cancel 33 14)
  have h₂ : Tiny P 14 (∫ y in Sᶜ, (f y:ℂ)*kernel z y ∂μ) := by
    have he' (y) (hy : y ∉ S) : ‖(f y:ℂ)*kernel z y‖ ≤ |f y| *P.e 16 := by
      have hu : P.B^16 ≤ ‖z-y‖ := by
        rw [← dist_eq_norm,dist_comm]; exact not_lt.mp hy
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,kernel,norm_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos P.pos _) hu) (abs_nonneg _)
    have hh := (hm.abs.integrableOn (s := Sᶜ)).mul_const (P.e 16)
    apply (norm_integral_le_of_norm_le hh
      ((ae_restrict_iff' hs.compl).mpr (Eventually.of_forall he'))).trans
    rw [integral_mul_const]
    have h₃ := setIntegral_le_integral hm.abs (Eventually.of_forall (fun _ ↦ abs_nonneg _))
      (s := Sᶜ)
    exact (mul_le_mul_of_nonneg_right (h₃.trans ht) (P.positive _).le).trans_eq (P.cancel 2 14)
  unfold field
  rw [← integral_add_compl hs hk]
  exact h₁.add h₂

end Laughlin.Plane

