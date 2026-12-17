import Laughlin.PlaneSymmetry
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Radial Cauchy estimates for normalized area -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}


/-- Lebesgue measure divided by π. -/
structure Planar (μ : Measure ℂ) : Prop where
  haar : μ.IsAddHaarMeasure
  unit_disc : μ.real (Metric.ball 0 1) = 1

namespace Planar
variable (H : Planar μ)
include H

theorem radial (z : ℂ) {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) :
    Integrable (fun y ↦ ‖kernel z y‖ * g (dist y z)) μ ∧
    (∫ y, ‖kernel z y‖ * g (dist y z) ∂μ) = 2 * ∫ x in Set.Ioi (0:ℝ), g x := by
  letI := H.haar
  let f := fun x : ℝ ↦ x⁻¹ * g x
  have he : Set.EqOn (fun t : ℝ ↦ t ^ (Module.finrank ℝ ℂ - 1) • f t) g (Set.Ioi 0) := by
    intro t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    simp [f,Complex.finrank_real_complex,ht']
  have hint : Integrable (fun y : ℂ ↦ f ‖y‖) μ :=
    (integrable_fun_norm_addHaar μ).mpr (hg.congr_fun he.symm measurableSet_Ioi)
  have hp : MeasurePreserving (MeasurableEquiv.subRight z) μ μ :=
    measurePreserving_sub_right μ z
  have he' : (fun y ↦ ‖kernel z y‖ * g (dist y z)) =
      (fun y : ℂ ↦ f ‖y‖) ∘ (MeasurableEquiv.subRight z) := by
    funext y; simp [kernel, norm_sub_rev z,dist_eq_norm,f]; rfl
  rw [he']
  refine ⟨(hp.integrable_comp hint.aestronglyMeasurable).mpr hint,?_⟩
  rw [show ∫ y, ((fun y : ℂ ↦ f ‖y‖) ∘ MeasurableEquiv.subRight z) y ∂μ =
      ∫ y, f ‖y‖ ∂μ from hp.integral_comp' (fun y ↦ f ‖y‖), integral_fun_norm_addHaar μ f,
    setIntegral_congr_fun measurableSet_Ioi he,H.unit_disc,Complex.finrank_real_complex]
  simp [two_mul]

theorem disc (z : ℂ) (hr : 0 ≤ r) :
    IntegrableOn (fun y ↦ ‖kernel z y‖) (Metric.ball z r) μ ∧
    (∫ y in Metric.ball z r, ‖kernel z y‖ ∂μ) = 2 * r := by
  let g := (Set.Ioo 0 r).indicator (fun _ ↦ (1:ℝ))
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by rw [Real.volume_Ioo]; finiteness))
  have he : (fun y ↦ ‖kernel z y‖ * g (dist y z)) =
      (Metric.ball z r).indicator (fun y ↦ ‖kernel z y‖) := by
    funext y
    rcases eq_or_ne y z with rfl | hne
    · simp [g,kernel,Set.indicator]
    simp [g,Set.indicator,Metric.mem_ball,dist_pos.mpr hne]
  have ht := H.radial z hg.integrableOn
  rw [he,integrable_indicator_iff measurableSet_ball,integral_indicator measurableSet_ball] at ht
  have hh : (∫ x in Set.Ioi 0, g x) = r := by
    unfold g
    rw [integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,Set.inter_eq_self_of_subset_left
        (show Set.Ioo (0:ℝ) r ⊆ Set.Ioi 0 from fun _ hx ↦ hx.1),
      setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hr]
    simp
  rwa [hh] at ht

end Planar
end Laughlin.Plane

