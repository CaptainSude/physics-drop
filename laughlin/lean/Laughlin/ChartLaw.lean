import Laughlin.Disintegrate

/-!
# Exact transport of physical probabilities

All the assumptions for changing coordinates are on the sphere and
disc areas, the metric, and rigid-motion and exchange symmetries.
-/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
namespace Laughlin.Tracer.Six

variable {S X : Type*} {δ : S → S → ℝ}

theorem sym_size (δ : S → S → ℝ) : Symmetric (fun x : Fin 6 → S ↦ size δ x) := by
  have h (x : Fin 6 → S) (e : Equiv.Perm (Fin 6)) : size δ (x ∘ e) ≤ size δ x := by
    apply diameter_le (diameter_nn _)
    intro i j hij
    have he : e i ≠ e j := e.injective.ne hij
    have h' := edge_le he (matrix δ x)
    simp only [matrix, if_neg hij, if_neg he,Function.comp_apply] at *
    exact h'
  intro x e
  exact le_antisymm (h x e) (by simpa [Function.comp_def] using h (x ∘ e) e.symm)

variable [MeasurableSpace X] [MeasurableSpace S] {ν : Measure S} {μ : Measure X}
  {d : X → X → ℝ} {a b : X} {C s : ℝ} {L : ℕ → ℝ} {A : ℝ}
  {W : ℕ → (Fin 6 → S) → ℝ}

namespace Atlas
variable (B : Atlas ν δ μ d a b C)

def pull (W : ℕ → (Fin 6 → S) → ℝ) (k : ℕ) := W k ∘ B.chart

theorem pull_meas (hm : ∀ k, Measurable (W k)) (k : ℕ) : Measurable (B.pull W k) :=
  (hm k).comp B.measurable

theorem pull_magnetic (H : Magnetic L (matrix δ) W A) :
    Magnetic L (distances d a b) (B.pull W) A := by
  refine ⟨H.start, H.grows, H.constant, ?_, ?_, ?_⟩
  · intro k p
    rw [← B.metric p]
    exact H.upper k _
  · intro k p
    rw [← B.metric p]
    exact H.lower k _
  · intro p hp
    have hs : Separated L (matrix δ) (B.chart ∘ p) := by
      intro i j hij
      simp only [Function.comp_apply,B.metric]
      exact hp i j hij
    have h := H.away _ hs
    simp only [Function.comp_apply, B.metric] at h
    exact h

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integral (hs : 0 < s) {f : (Fin 6 → S) → ℝ} (hm : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hp : Symmetric f) (hr : Rigid δ f) :
    (∫ x, f x ∂configMeasure ν 6) = (10*s) *
      ∫ p, jac (radius s p.1) (radii d a p.2) * f (B.chart (point s p)) ∂base μ := by
  have h := B.polar hm.ennreal_ofReal (fun x e ↦ congrArg _ (hp x e))
    (fun x y h ↦ congrArg _ (hr x y h)) hs
  have hf := density_meas (L := fun _ ↦ s) (W := fun _ ↦ f ∘ B.chart) B.disc
    (a := a) (fun _ ↦ hm.comp B.measurable) 0
  have he : Measurable (fun p ↦ jac (radius s p.1) (radii d a p.2) *
      f (B.chart (point s p))) := hf
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦
      mul_nonneg (jac_pos _ _).le (hn _)) he.aestronglyMeasurable,
    h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  unfold integralAt
  simp_rw [ENNReal.ofReal_mul (jac_pos _ _).le]

theorem event (hs : 0 < s) {f : (Fin 6 → S) → ℝ} (hm : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hp : Symmetric f) (hr : Rigid δ f) {E : Set ℝ}
    (he : MeasurableSet E) :
    (∫ x in {x | size δ x ∈ E}, f x ∂configMeasure ν 6) =
      (10*s) * ∫ p in {p | theta d a b s p ∈ E},
        jac (radius s p.1) (radii d a p.2) * f (B.chart (point s p)) ∂base μ := by
  let U := {x : Fin 6 → S | size δ x ∈ E}
  have hU : MeasurableSet U := he.preimage (B.sphere.meas_size 5)
  have hV : MeasurableSet {p | theta d a b s p ∈ E} := he.preimage (meas_theta B.disc a b s)
  have hu : Symmetric (U.indicator f) := by
    intro x e
    have hsize : size δ (x ∘ e) = size δ x := sym_size δ x e
    have h : x ∘ e ∈ U ↔ x ∈ U := by simp [U]; rw [hsize]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem (h.mpr hx), indicator_of_mem hx, hp x e]
    · rw [indicator_of_notMem (mt h.mp hx), indicator_of_notMem hx]
  have hv : Rigid δ (U.indicator f) := by
    intro x y hxy
    have h : x ∈ U ↔ y ∈ U := by simp [U,size,hxy]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem (h.mp hx), hr x y hxy]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt h.mpr hx)]
  rw [← integral_indicator hU, ← integral_indicator hV,
    B.integral hs (hm.indicator hU) (fun _ ↦ indicator_nonneg (fun x _ ↦ hn x) _) hu hv]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  have h : size δ (B.chart (point s p)) = theta d a b s p := by rw [size,B.metric]; rfl
  have hx : B.chart (point s p) ∈ U ↔ p ∈ {p | theta d a b s p ∈ E} := by
    change size δ (B.chart (point s p)) ∈ E ↔ theta d a b s p ∈ E; rw [h]
  dsimp only
  by_cases e : B.chart (point s p) ∈ U
  · rw [indicator_of_mem e, indicator_of_mem (hx.mp e)]
  · rw [indicator_of_notMem e, indicator_of_notMem (mt hx.mpr e), mul_zero]

variable (H : Magnetic L (matrix δ) W A) (hm : ∀ k, Measurable (W k))
  (hp : ∀ k, Symmetric (W k)) (hr : ∀ k, Rigid δ (W k))
include H hm hp hr

theorem transport (k : ℕ) {E : Set ℝ} (he : MeasurableSet E) :
    probability (configMeasure ν 6) (W k) {x | size δ x ∈ E} =
    probability (base μ) (density d a L (B.pull W) k) {p | theta d a b (L k) p ∈ E} := by
  have hs : 0 < L k := by linarith [H.start k]
  have hn := fun x ↦ (H.positive k x).le
  unfold probability
  rw [B.event hs (hm k) hn (hp k) (hr k) he,
    B.integral hs (hm k) hn (hp k) (hr k), mul_div_mul_left _ _ (by positivity)]
  rfl

end Atlas
end Laughlin.Tracer.Six

