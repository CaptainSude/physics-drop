import Laughlin.Rescaling

/-!
# Partial collisions have area zero

This follows from the same quadratic area growth used in the integrability
estimates. Nullity by itself would not have implied those estimates.
-/

noncomputable section
open MeasureTheory Function Real Set Filter
open scoped Topology
namespace Laughlin.Tracer

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {C : ℝ} {m n : ℕ}

theorem AreaGrowth.ae_pos {h : X → ℝ} (g : AreaGrowth μ h C) :
    ∀ᵐ x ∂μ, 0 < h x := by
  have hlim : Tendsto (fun t : ℝ ↦ C * exp (-t) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.pow 2).const_mul C
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  refine le_antisymm (ge_of_tendsto hlim ?_) measureReal_nonneg
  refine Eventually.of_forall fun r ↦ ?_
  refine le_trans (measureReal_mono ?_) (g.ball _ (exp_pos _))
  exact fun x hx ↦ (le_of_not_gt hx).trans (exp_pos _).le

theorem Geometry.ae_anchor (G : Geometry μ d C) (a : X) (m : ℕ) :
    ∀ᵐ x ∂configMeasure μ m, ∀ i, 0 < d a (x i) :=
  ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ) i).quasiMeasurePreserving.ae
    (G.area a).ae_pos

theorem Geometry.ae_pair (G : Geometry μ d C) (i j : Fin (n+1)) (hne : i ≠ j) :
    ∀ᵐ x ∂configMeasure μ (n+1), 0 < d (x i) (x j) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  have h : ∀ᵐ p ∂μ.prod (configMeasure μ n), 0 < d p.1 (p.2 k) := by
    have hm : Measurable (fun p : X × (Fin n → X) ↦ (p.1, p.2 k)) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (G.meas.comp hm))).mpr
    exact Eventually.of_forall fun x ↦ (G.ae_anchor x n).mono fun _ hx ↦ hx k
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) i)
    |>.quasiMeasurePreserving
  exact hp.ae h

theorem Geometry.ae_regular (G : Geometry μ d C) (n : ℕ) :
    ∀ᵐ x ∂configMeasure μ (n+1), Positive (matrix d x) := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h ↦ (h hij).elim
  exact (G.ae_pair i j hij).mono fun _ hx _ ↦ by simpa [matrix, hij] using hx

theorem Positive.attach {D : Distances m} (h : Positive D) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) : Positive (attachVertex D a) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [attachVertex, ha]
  exact fun hij ↦ h _ _ hij

theorem UnitDiag.attach {D : Distances m} (h : UnitDiag D) (a : Fin m → ℝ) :
    UnitDiag (attachVertex D a) := by
  intro i
  cases i using Fin.cases <;> simp [attachVertex, h _]

omit [MeasurableSpace X] in
theorem matrix_diag (d : X → X → ℝ) (x : Fin m → X) :
    UnitDiag (matrix d x) := by intro; simp [matrix]

omit [MeasurableSpace X] in
theorem anchored_diag (d : X → X → ℝ) (a b : X) (x : Fin 4 → X) :
    UnitDiag (anchored d a b x) :=
  ((matrix_diag _ _).attach _).attach _

theorem Geometry.ae_shape (G : Geometry μ d C) (a b : X) :
    ∀ᵐ x ∂configMeasure μ 4, Positive (anchored d a b x) := by
  filter_upwards [G.ae_regular 3, G.ae_anchor a 4, G.ae_anchor b 4] with x hx ha hb
  apply (hx.attach (a := d a ∘ x) ha).attach
  intro i
  cases i using Fin.cases <;> simp [hb]

end Laughlin.Tracer
