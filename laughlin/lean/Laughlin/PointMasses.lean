import Laughlin.CoherentTail

/-! # Coherent resolution of the bulk with finitely many pins -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Filter

variable {X G : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {c r : ℝ} {m : ℕ}

/-- r=0 in the free system and r=1 in the pinned system. -/
def mixed (μ : Measure X) (m : ℕ) (c r : ℝ) : Measure (X ⊕ Fin m) :=
  ENNReal.ofReal c • μ.map Sum.inl + ENNReal.ofReal r • Measure.count.map Sum.inr

theorem mixed_integral {g : X ⊕ Fin m → G} (h : StronglyMeasurable g)
    (hb : ∀ x, ‖g x‖ ≤ 1) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Integrable g (mixed μ m c r) ∧
    (∫ x, g x ∂(mixed μ m c r)) =
      c • (∫ x, g (.inl x) ∂μ) + r • ∑ i, g (.inr i) := by
  have h₁ : Integrable g (μ.map Sum.inl) :=
    Integrable.of_bound h.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have h₂ : Integrable g (Measure.count.map (Sum.inr : Fin m → X ⊕ Fin m)) :=
    Integrable.of_bound h.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have h₃ := h₁.smul_measure (ENNReal.ofReal_ne_top (r := c))
  have h₄ := h₂.smul_measure (ENNReal.ofReal_ne_top (r := r))
  refine ⟨h₃.add_measure h₄,?_⟩
  rw [mixed,integral_add_measure h₃ h₄,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hr,
    integral_map measurable_inl.aemeasurable h.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable h.aestronglyMeasurable,integral_count]

variable {d : X → X → ℝ} {N : ℝ}

def atSite (p : Fin m → X) : X ⊕ Fin m → X := Sum.elim id p

theorem mixed_area (G : Tracer.SphereArea μ d) (p : Fin m → X) (x : X)
    (hN : 0 ≤ N) (hc : 0 ≤ c) (hc' : c ≤ 8*N) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Integrable (fun y ↦ exp (-(√N*d (atSite p y) x))) (mixed μ m c r) ∧
    (∫ y, exp (-(√N*d (atSite p y) x)) ∂(mixed μ m c r)) ≤ 128+m := by
  have hm : Measurable (atSite p) := measurable_id.sumElim (measurable_of_finite _)
  have hd : Measurable (fun y ↦ d (atSite p y) x) := G.meas.comp (hm.prodMk measurable_const)
  have he : Measurable (fun y ↦ exp (-(√N*d (atSite p y) x))) :=
    (measurable_const.mul hd).neg.exp
  have hb y : ‖exp (-(√N*d (atSite p y) x))‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (sqrt_nonneg _) ((G.area _).nn _))
  obtain ⟨hi,heq⟩ := mixed_integral (μ := μ) he.stronglyMeasurable hb hc hr
  refine ⟨hi,?_⟩
  rw [heq,smul_eq_mul,smul_eq_mul]
  apply le_trans _ (area_total G N hN p x hc hc')
  exact add_le_add le_rfl (mul_le_of_le_one_left
    (Finset.sum_nonneg fun i _ ↦ (exp_pos _).le) hr')

end Laughlin.Transport
