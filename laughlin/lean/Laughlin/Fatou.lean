import Laughlin.Sobolev

/-! # Passing integral bounds to the limit -/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Real Set
open scoped Topology ENNReal
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem inherit_bound {g : ℕ → Y → ℝ} {f : Y → ℝ} {C : ℝ}
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ∀ j, Integrable (g j) ν) (hg : ∀ j x, 0 ≤ g j x)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun j ↦ g j x) atTop (𝓝 (f x)))
    (h : ∀ j, (∫ x, g j x ∂ν) ≤ C) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ C := by
  let G := fun j x ↦ ENNReal.ofReal (g j x)
  have hc : 0 ≤ C := (integral_nonneg (μ := ν) (f := g 0) (hg 0)).trans (h 0)
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun j ↦ G j x) atTop ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hl] with x hx
        exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun j ↦ ∫⁻ x, G j x ∂ν) atTop :=
        lintegral_liminf_le' fun j ↦ (hi j).aemeasurable.ennreal_ofReal
      _ ≤ _ := by
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        apply Eventually.of_forall
        intro j
        unfold G
        rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (Eventually.of_forall (hg j))]
        exact ENNReal.ofReal_le_ofReal (h j)
  have hp : 0 ≤ᵐ[ν] f := Eventually.of_forall hn
  have hi' : Integrable f ν := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hp, ENNReal.ofReal_le_ofReal_iff hc] at hle
  exact ⟨hi',hle⟩

end Laughlin.Weighted
