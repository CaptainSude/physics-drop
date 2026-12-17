import Laughlin.Magnetic

/-!
# Integral and probability convergence

This file separates the two uses of dominated convergence from the
geometry. In particular it handles the entire subcritical case.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Laughlin.Tracer

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The unnormalized masses and the normalized densities both converge. -/
structure LawLimit (μ : Measure X) (W : ℕ → X → ℝ) (w : X → ℝ) : Prop where
  integrable : ∀ n, Integrable (W n) μ
  limit_integrable : Integrable w μ
  mass_pos : 0 < ∫ x, w x ∂μ
  mass : Tendsto (fun n ↦ ∫ x, W n x ∂μ) atTop (𝓝 (∫ x, w x ∂μ))
  L1 : Tendsto (fun n ↦ ∫ x, |W n x - w x| ∂μ) atTop (𝓝 0)
  tv : Tendsto (fun n ↦ ∫ x, |normalized μ (W n) x - normalized μ w x| ∂μ)
    atTop (𝓝 0)

theorem dominated_law {W : ℕ → X → ℝ} {w : X → ℝ} (g : X → ℝ)
    (hg : Integrable g μ) (hw : Integrable w μ)
    (hn : ∀ x, 0 ≤ w x) (hp : 0 < ∫ x, w x ∂μ)
    (hm : ∀ n, AEStronglyMeasurable (W n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖W n x‖ ≤ g x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ W n x) atTop (𝓝 (w x))) :
    LawLimit μ W w := by
  have hW := fun n ↦ hg.mono' (hm n) (hb n)
  have mass := tendsto_integral_of_dominated_convergence g hm hg hb hl
  have lone : Tendsto (fun n ↦ ∫ x, |W n x - w x| ∂μ) atTop (𝓝 0) := by
    have ha : ∀ n, AEStronglyMeasurable (fun x ↦ |W n x - w x|) μ :=
      fun n ↦ ((hW n).sub hw).abs.aestronglyMeasurable
    have hba : ∀ n, ∀ᵐ x ∂μ, ‖|W n x - w x|‖ ≤ g x + w x := by
      intro n
      filter_upwards [hb n] with x hx
      rw [Real.norm_eq_abs, abs_abs]
      have h := norm_sub_le (W n x) (w x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs (w x), abs_of_nonneg (hn x)] at h
      exact h.trans (add_le_add_right hx _)
    have hla : ∀ᵐ x ∂μ, Tendsto (fun n ↦ |W n x - w x|) atTop (𝓝 0) := by
      filter_upwards [hl] with x hx
      simpa using (hx.sub_const (w x)).abs
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ g x + w x) ha
      (hg.add hw) hba (f := fun _ ↦ 0) hla
  exact ⟨hW, hw, hp, mass, lone, normalize_limit hW hw hn hp mass lone⟩

/-- At most five particles. All nonempty fixed-particle sectors are included. -/
theorem diffuse [IsProbabilityMeasure μ] {d : X → X → ℝ} {C : ℝ} {n : ℕ}
    {L : ℕ → ℝ} {W : ℕ → (Fin (n+1) → X) → ℝ} {A : ℝ}
    (G : Geometry μ d C) (hn : n+1 < 6) (H : Magnetic L (matrix d) W A)
    (hm : ∀ k, Measurable (W k)) :
    LawLimit (configMeasure μ (n+1)) W (fun x ↦ weight (matrix d x)) := by
  have hw := G.subcritical hn
  refine dominated_law _ (hw.const_mul A) hw (fun _ ↦ (weight_pos _).le)
    (positive_mass hw (fun _ ↦ weight_pos _)) (fun k ↦ (hm k).aestronglyMeasurable) ?_ ?_
  · intro k
    filter_upwards [G.ae_regular n] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (H.positive k x)]
    exact H.uncut k hx (matrix_diag _ _)
  · exact (G.ae_regular n).mono fun _ hx ↦ H.fixed_limit hx

end Laughlin.Tracer

