import Laughlin.Caps

/-!
# Change of coordinates for independent positions

Tensorization of a weighted one-point integral formula. We use nonnegative
integrals so the result does not need an a priori integrability assumption.
-/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace Laughlin.Tracer

variable {n : ℕ} {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
  {ν : Measure S} {μ : Measure X}

theorem measurable_cons :
    Measurable (fun p : S × (Fin n → S) ↦ (Fin.cons p.1 p.2 : Fin (n+1) → S)) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases
  · exact measurable_fst
  · rename_i k; exact (measurable_pi_apply k).comp measurable_snd

theorem meas_cons_fixed (v : S) :
    Measurable (fun x : Fin n → S ↦ (Fin.cons v x : Fin (n+1) → S)) :=
  measurable_cons.comp (measurable_const.prodMk measurable_id)

theorem lintegral_cons [IsProbabilityMeasure ν] {f : (Fin (n+1) → S) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂configMeasure ν (n+1) =
      ∫⁻ v, ∫⁻ x, f (Fin.cons v x) ∂configMeasure ν n ∂ν := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ S) 0
  have hp : MeasurePreserving (⇑e.symm) (ν.prod (configMeasure ν n))
      (configMeasure ν (n+1)) := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ν) 0).symm
  have he (v : S) (x : Fin n → S) : e.symm (v,x) = Fin.cons v x := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  rw [← hp.lintegral_comp hf, lintegral_prod (fun p ↦ f (e.symm p)) (hf.comp hp.measurable).aemeasurable]
  simp_rw [he]

theorem pi_set_meas {U : Set S} (hu : MeasurableSet U) :
    MeasurableSet {y : Fin n → S | ∀ i, y i ∈ U} := by
  rw [setOf_forall]
  exact MeasurableSet.iInter (fun i ↦ hu.preimage (measurable_pi_apply i))

theorem tensor_map [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : Set S} {j : X → ℝ≥0∞} {φ : X → S}
    (hu : MeasurableSet U) (hj : Measurable j) (hφ : Measurable φ)
    (hj' : ∀ x, j x ≠ ⊤)
    (h : ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ y, U.indicator f y ∂ν = ∫⁻ x, j x * f (φ x) ∂μ)
    {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, {y : Fin n → S | ∀ i, y i ∈ U}.indicator f y ∂configMeasure ν n =
      ∫⁻ x, (∏ i, j (x i)) * f (φ ∘ x) ∂configMeasure μ n := by
  induction n with
  | zero =>
    let w : Fin 0 → S := Fin.elim0
    have hl (y : Fin 0 → S) :
        {y : Fin 0 → S | ∀ i, y i ∈ U}.indicator f y = f w := by
      rw [indicator_of_mem (show y ∈ {y : Fin 0 → S | ∀ i, y i ∈ U} from
        fun i ↦ Fin.elim0 i), Subsingleton.elim y w]
    have hr (x : Fin 0 → X) : f (φ ∘ x) = f w := congrArg f (Subsingleton.elim _ _)
    simp_rw [hl,hr]; simp
  | succ n ih =>
    have hφ' : Measurable (fun x : Fin (n+1) → X ↦ φ ∘ x) :=
      measurable_pi_lambda _ fun i ↦ hφ.comp (measurable_pi_apply _)
    have hjm : Measurable (fun x : Fin (n+1) → X ↦ ∏ i, j (x i)) :=
      Finset.measurable_prod _ fun _ _ ↦ hj.comp (measurable_pi_apply _)
    rw [lintegral_cons (hf.indicator (pi_set_meas hu)), lintegral_cons (f := fun x ↦ (∏ i, j (x i)) * f (φ ∘ x))
      (hjm.mul (hf.comp hφ'))]
    let g := fun v : S ↦ ∫⁻ y, {y : Fin n → S | ∀ i, y i ∈ U}.indicator
      (fun y ↦ f (Fin.cons v y)) y ∂configMeasure ν n
    have hg : Measurable g := by
      apply Measurable.lintegral_prod_right' (f :=
        fun p : S × (Fin n → S) ↦ {y : Fin n → S | ∀ i, y i ∈ U}.indicator
          (fun y ↦ f (Fin.cons p.1 y)) p.2)
      have he : (fun p : S × (Fin n → S) ↦ {y : Fin n → S | ∀ i, y i ∈ U}.indicator
          (fun y ↦ f (Fin.cons p.1 y)) p.2) =
          (Prod.snd ⁻¹' {y : Fin n → S | ∀ i, y i ∈ U}).indicator
            (fun p ↦ f (Fin.cons p.1 p.2)) := by
        ext p; simp [Set.indicator]
      rw [he]
      exact (hf.comp measurable_cons).indicator ((pi_set_meas hu).preimage measurable_snd)
    refine Eq.trans ?_ ((h g hg).trans ?_)
    · apply lintegral_congr; intro v
      by_cases hv : v ∈ U
      · rw [indicator_of_mem hv]
        unfold g
        apply lintegral_congr; intro y
        have hmem : (Fin.cons v y : Fin (n+1) → S) ∈ {y | ∀ i, y i ∈ U} ↔
            y ∈ {y : Fin n → S | ∀ i, y i ∈ U} := by
          simp only [mem_setOf_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hv, true_and]
        by_cases hyy : y ∈ {y : Fin n → S | ∀ i, y i ∈ U}
        · rw [indicator_of_mem (hmem.mpr hyy), indicator_of_mem hyy]
        · rw [indicator_of_notMem (mt hmem.mp hyy), indicator_of_notMem hyy]
      · rw [indicator_of_notMem hv]
        simp [Set.indicator, Fin.forall_fin_succ, hv]
    · apply lintegral_congr; intro v
      unfold g
      rw [ih (f := fun y ↦ f (Fin.cons (φ v) y)) (hf.comp (meas_cons_fixed _)), ← lintegral_const_mul' _ _ (hj' _)]
      apply lintegral_congr; intro y
      have he : (φ ∘ (Fin.cons v y : Fin (n+1) → X)) = Fin.cons (φ v) (φ ∘ y) := by
        ext i; cases i using Fin.cases <;> simp
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, he, mul_assoc]

end Laughlin.Tracer

