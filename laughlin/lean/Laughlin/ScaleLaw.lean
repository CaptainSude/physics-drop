import Laughlin.SixScales
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The joint logarithmic scale and shape law

The limiting density factors into Lebesgue measure on the unit interval
and the normalized four-coordinate shape law. The convergence of both
masses and densities is proved before marginalizing over the shape.
-/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Laughlin.Tracer.Six

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {d : X → X → ℝ} {a b : X} {C : ℝ}
  {L : ℕ → ℝ} {W : ℕ → Chart X → ℝ} {A : ℝ}

abbrev base (μ : Measure X) := (volume : Measure ℝ).prod (configMeasure μ 4)

theorem ae_time (μ : Measure X) (s : ℝ) : ∀ᵐ p ∂base μ, p.1 ≠ s := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s := by
    apply ae_iff.mpr
    simp
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem decay_integrable : Integrable decay := by
  apply Integrable.add
  · exact (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
  · exact IntegrableOn.integrable_indicator ((integrableOn_exp_neg_Ioi 0).const_mul (exp 1)) measurableSet_Ioi

theorem point_meas (t : ℝ) : Measurable (point (X := X) t) :=
  (measurable_const.mul measurable_fst).neg.prodMk measurable_snd

variable (G : Geometry μ d C)
include G

theorem radii_meas (a : X) (i : Fin 6) : Measurable (fun x ↦ radii d a x i) := by
  cases i using Fin.cases with
  | zero => exact measurable_const
  | succ i =>
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ i => exact (G.area a).meas.comp (measurable_pi_apply i)

theorem density_meas (hm : ∀ n, Measurable (W n)) (n : ℕ) :
    Measurable (density d a L W n) := by
  have hr : Measurable (fun p : Chart X ↦ radius (L n) p.1) :=
    (measurable_const.mul measurable_fst).neg.exp
  apply Measurable.mul _ ((hm n).comp (point_meas _))
  apply Measurable.exp
  apply Measurable.sub (measurable_const.mul hr.log)
  apply Measurable.mul measurable_const
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_const.add ((hr.pow_const 2).mul
    (((radii_meas G a i).comp measurable_snd).pow_const 2))).log

variable [IsProbabilityMeasure μ]

theorem ae_good (a b : X) : ∀ᵐ p ∂base μ, Positive (anchored d a b p.2) :=
  Measure.quasiMeasurePreserving_snd.ae (G.ae_shape a b)

theorem window_int (hab : d a b = 1) (z : ℝ) :
    Integrable (window d a b z) (base μ) := by
  have h : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioo 0 z) volume := integrableOn_const (by simp [Real.volume_Ioo])
  exact (h.integrable_indicator measurableSet_Ioo).mul_prod (G.shape_integrable hab)

omit G [MeasurableSpace X] in
theorem window_nonneg (a b : X) (z : ℝ) (p : Chart X) : 0 ≤ window d a b z p :=
  mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (weight_pos _).le

omit G in
theorem window_mass {z : ℝ} (hz : 0 ≤ z) :
    (∫ p, window d a b z p ∂base μ) = z * ∫ x, shape d a b x ∂configMeasure μ 4 := by
  unfold window base
  rw [integral_prod_mul, integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo,
    sub_zero, max_eq_left hz, smul_eq_mul, mul_one]

def bound (d : X → X → ℝ) (a b : X) (A : ℝ) (p : Chart X) :=
  A * (decay p.1 * (shape d a b p.2 + 1))

theorem bound_integrable (hab : d a b = 1) (A : ℝ) :
    Integrable (bound d a b A) (base μ) :=
  (decay_integrable.mul_prod ((G.shape_integrable hab).add (integrable_const 1))).const_mul A

variable (H : Magnetic L (distances d a b) W A)
include H

theorem ae_bound (n : ℕ) : ∀ᵐ p ∂base μ, ‖density d a L W n p‖ ≤ bound d a b A p :=
  (ae_good G a b).mono fun _ hp ↦ envelope H hp n

theorem ae_limit : ∀ᵐ p ∂base μ, Tendsto (fun n ↦ density d a L W n p) atTop
    (𝓝 (window d a b 1 p)) := by
  filter_upwards [ae_good G a b, ae_time μ 0, ae_time μ 1] with p hp hz ho
  by_cases ht : p.1 ∈ Ioo (0:ℝ) 1
  · rw [window, indicator_of_mem ht, one_mul]
    exact inside H hp ht.1 ht.2
  · rw [window, indicator_of_notMem ht, zero_mul]
    apply outside H hp
    simp only [mem_Ioo] at ht
    exact or_iff_not_imp_left.mpr fun h ↦ lt_of_le_of_ne
      (le_of_not_gt fun g ↦ ht ⟨lt_of_le_of_ne (le_of_not_gt h) hz.symm, g⟩) ho.symm

/-- Joint total variation convergence on the full chart, including both
tails and all near-diagonal sets. -/
theorem joint (hab : d a b = 1) (hm : ∀ n, Measurable (W n)) :
    LawLimit (base μ) (density d a L W) (window d a b 1) := by
  refine dominated_law _ (bound_integrable G hab A) (window_int G hab _)
    (window_nonneg _ _ _) ?_ (fun n ↦ (density_meas G hm n).aestronglyMeasurable)
    (ae_bound G H) (ae_limit G H)
  rw [window_mass zero_le_one, one_mul]
  exact G.shape_mass_pos hab

end Laughlin.Tracer.Six

