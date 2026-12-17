import Laughlin.Stereographic

/-!
# The six-position formula

The factor 10s is exact. The first five comes from the possible farthest
neighbors and 2s from the change of variable for squared chordal distance.
-/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace Laughlin.Tracer.Six.Atlas

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
  {ν : Measure S} {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {δ : S → S → ℝ} {d : X → X → ℝ} {a b : X} {C s : ℝ}
  (B : Atlas ν δ μ d a b C)
  {F : (Fin 6 → S) → ℝ≥0∞} (hf : Measurable F) (hs : Symmetric F) (hr : Rigid δ F)

def capIntegral (F : (Fin 6 → S) → ℝ≥0∞) (l : ℝ) :=
  ∫⁻ x, factors d a (l,x) * F (B.chart (l,x)) ∂configMeasure μ 4

include hf

omit [IsProbabilityMeasure ν] in
theorem capIntegral_meas : Measurable (B.capIntegral F) :=
  (B.factors_meas.mul (hf.comp B.measurable)).lintegral_prod_right'

include hs hr

theorem fix_anchors (w v : S) (hv : square δ w v ∈ Ioo (0:ℝ) 1) (strict : Bool) :
    (∫⁻ y : Fin 4 → S, (sector strict (δ w) 0).indicator
        (fun z ↦ F (Fin.cons w z)) (Fin.cons v y) ∂configMeasure ν 4) =
      B.capIntegral F (logRadius (square δ w v)) := by
  obtain ⟨φ,hφ,harea,hφd⟩ := B.cap_map w v hv
  let U := {y | compareRadius strict (δ w y) (δ w v)}
  have hU : MeasurableSet U := by
    cases strict
    · exact measurableSet_le (B.sphere.area w).meas measurable_const
    · exact measurableSet_lt (B.sphere.area w).meas measurable_const
  let f := fun y : Fin 4 → S ↦ F (pair v w y)
  have hm : Measurable f := (hf.comp (meas_cons_fixed v)).comp (meas_cons_fixed w)
  have he := tensor_map hU (B.element_meas (logRadius (square δ w v))) hφ
    (fun _ ↦ ENNReal.ofReal_ne_top) (harea strict) hm
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr; intro y
    have h : Fin.cons v y ∈ sector strict (δ w) 0 ↔
        y ∈ {y : Fin 4 → S | ∀ i, y i ∈ U} := sector_cons _ _ _ _
    by_cases e : Fin.cons v y ∈ sector strict (δ w) 0
    · rw [indicator_of_mem e, indicator_of_mem (h.mp e)]; exact sym_pair hs v w y
    · rw [indicator_of_notMem e, indicator_of_notMem (mt h.mpr e)]
  · apply lintegral_congr; intro x
    exact congrArg (fun z ↦ (∏ i, element d a (logRadius (square δ w v)) (x i)) * z)
      (hr _ _ ((hφd x).trans (B.metric _).symm))

def integralAt (F : (Fin 6 → S) → ℝ≥0∞) (s : ℝ) :=
  ∫⁻ p, ENNReal.ofReal (jac (radius s p.1) (radii d a p.2)) *
    F (B.chart (point s p)) ∂base μ

omit hs hr in
theorem radius_integral (h : 0 < s) (w : S) :
    (∫⁻ v, B.capIntegral F (logRadius (square δ w v)) ∂ν) =
      ENNReal.ofReal (2*s) * B.integralAt F s := by
  rw [radial_formula B.sphere w h (B.capIntegral_meas hf)]
  have he : (∫⁻ t, ENNReal.ofReal (2*s*areaFactor (radius s t) 1) *
      B.capIntegral F (-(s*t))) =
      ∫⁻ p, ENNReal.ofReal (2*s*areaFactor (radius s p.1) 1) *
        (factors d a (point s p) * F (B.chart (point s p))) ∂base μ := by
    have hm : Measurable (fun p : Chart X ↦
        ENNReal.ofReal (2*s*areaFactor (radius s p.1) 1) *
          (factors d a (point s p) * F (B.chart (point s p)))) := by
      have ht : Measurable (fun p : Chart X ↦ radius s p.1) :=
        (measurable_const.mul measurable_fst).neg.exp
      exact (measurable_const.mul (measurable_area ht measurable_const)).ennreal_ofReal.mul
        ((B.factors_meas.mul (hf.comp B.measurable)).comp (point_meas _))
    rw [lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr; intro t
    unfold capIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [he, integralAt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro p
  rw [← mul_assoc, jac_factors d a p h, mul_assoc]

theorem fix_pole (h : 0 < s) (w : S) :
    (∫⁻ y : Fin 5 → S, F (Fin.cons w y) ∂configMeasure ν 5) =
      (4+1 : ℝ≥0∞) * (ENNReal.ofReal (2*s) * B.integralAt F s) := by
  have hm : Measurable (fun y : Fin 5 → S ↦ F (Fin.cons w y)) := hf.comp (meas_cons_fixed _)
  refine farthest (B.sphere.area w).meas hm (sym_fixed hs w) ?_
  intro strict
  rw [lintegral_cons (hm.indicator (sector_meas (B.sphere.area w).meas strict 0)),
    ← B.radius_integral hf h w]
  exact lintegral_congr_ae ((square_ae B.sphere w).mono
    fun v hv ↦ B.fix_anchors hf hs hr w v hv strict)

theorem polar (h : 0 < s) :
    (∫⁻ y, F y ∂configMeasure ν 6) = ENNReal.ofReal (10*s) * B.integralAt F s := by
  rw [lintegral_cons (n := 5) hf]
  simp_rw [B.fix_pole hf hs hr h]
  rw [lintegral_const, measure_univ, mul_one, ← mul_assoc]
  have he : (4+1 : ℝ≥0∞) * ENNReal.ofReal (2*s) = ENNReal.ofReal (10*s) := by
    rw [show 10*s = (4+1)*(2*s) by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [he]

end Laughlin.Tracer.Six.Atlas

