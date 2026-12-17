import Laughlin.Caps
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Distribution of a single stereographic radius

The square of half-chord distance has the uniform law. Its change of
variables to −log r/L is proved here from the cap area identity.
-/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace Laughlin.Tracer.Six

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  {δ : S → S → ℝ} {s : ℝ}

def square (δ : S → S → ℝ) (w v : S) := δ w v ^ 2

theorem uniform_square (G : SphereArea ν δ) (w : S) :
    ν.map (square δ w) = volume.restrict (Ioo (0:ℝ) 1) := by
  have hm : Measurable (square δ w) := (G.area w).meas.pow_const 2
  refine Measure.ext_of_Iic _ _ fun z ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt z 0 with hz | hz
  · have h : ν (square δ w ⁻¹' Iic z) = 0 := by
      have hh : ∀ᵐ x ∂ν, z < square δ w x := (G.area w).ae_pos.mono fun _ hx ↦
        hz.trans_lt (pow_pos hx 2)
      simpa [preimage, Set.ext_iff] using ae_iff.mp hh
    have e : Iic z ∩ Ioo (0:ℝ) 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h' ↦ (not_le.mpr h'.2.1) (le_trans h'.1 hz)
    rw [e, measure_empty, h]
  rcases lt_or_ge z 1 with hz' | hz'
  · have e : square δ w ⁻¹' Iic z = {x | δ w x ≤ √z} := by
      ext x
      exact (le_sqrt ((G.area w).nn x) hz.le).symm
    have e' : Iic z ∩ Ioo (0:ℝ) 1 = Ioc 0 z := by
      ext x; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]; grind
    rw [e,e',volume_Ioc,sub_zero]
    have h := G.cap w _ (sqrt_pos_of_pos hz) (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    rw [sq_sqrt hz.le] at h
    have h₁ := congrArg ENNReal.ofReal h
    rw [ofReal_measureReal] at h₁
    exact h₁
  · have e : square δ w ⁻¹' Iic z = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      exact (pow_le_one₀ ((G.area w).nn x) (G.unit w x)).trans hz'
    have e' : Iic z ∩ Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 :=
      inter_eq_right.mpr fun _ h ↦ h.2.le.trans hz'
    simp [e, e', volume_Ioo]

theorem square_ae (G : SphereArea ν δ) (w : S) :
    ∀ᵐ v ∂ν, square δ w v ∈ Ioo (0:ℝ) 1 := by
  have hm : Measurable (square δ w) := (G.area w).meas.pow_const 2
  apply (ae_map_iff hm.aemeasurable measurableSet_Ioo).mp
  rw [uniform_square G w]
  exact ae_restrict_mem measurableSet_Ioo

def logRadius (u : ℝ) := log (u/(1-u)) / 2

def latitude (s t : ℝ) := radius s t ^ 2 / (1 + radius s t ^ 2)

theorem logRadius_meas : Measurable logRadius :=
  (measurable_id.div (measurable_const.sub measurable_id)).log.div measurable_const

theorem latitude_range (hs : 0 < s) :
    latitude s '' Set.univ = Ioo (0:ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨t,_,rfl⟩
    have hr := radius_pos s t
    unfold latitude
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  · rintro ⟨h,h'⟩
    have h₀ := sub_pos.mpr h'
    refine ⟨-logRadius u / s, mem_univ _, ?_⟩
    unfold latitude radius logRadius
    rw [← exp_nat_mul, show (2:ℕ) * (-(s * (-(log (u/(1-u))/2)/s))) =
      log (u/(1-u)) by push_cast; field_simp, exp_log (div_pos h h₀)]
    field_simp
    ring

theorem inverse_radius (s t : ℝ) : logRadius (latitude s t) = -(s*t) := by
  let r := radius s t
  have hr : 0 < r := radius_pos _ _
  have h : latitude s t / (1-latitude s t) = r^2 := by
    change r^2/(1+r^2)/(1-r^2/(1+r^2)) = r^2
    have e : 1-r^2/(1+r^2) = 1/(1+r^2) := by field_simp; ring
    rw [e]; field_simp
  rw [logRadius, h, log_pow]
  simp [r,radius]; ring

theorem latitude_injective (hs : 0 < s) : Function.Injective (latitude s) := by
  intro x y hx
  have h := congrArg logRadius hx
  rw [inverse_radius, inverse_radius, neg_inj] at h
  exact mul_left_cancel₀ hs.ne' h

def areaFactor (r v : ℝ) := r^2 / metricFactor r v ^ 2

theorem areaFactor_pos {r : ℝ} (hr : 0 < r) (v : ℝ) : 0 < areaFactor r v :=
  div_pos (pow_pos hr _) (pow_pos (metric_pos _ _) _)

theorem latitude_prime (s t : ℝ) :
    HasDerivAt (latitude s) (-(2*s*areaFactor (radius s t) 1)) t := by
  have h : HasDerivAt (radius s) (radius s t * (-(s*1))) t :=
    ((hasDerivAt_id' t).const_mul s).neg.exp
  have hd := h.pow 2
  convert hd.div (hd.const_add 1) (by simp only [Pi.pow_apply]; positivity) using 1
  simp only [areaFactor, metricFactor, Pi.pow_apply, one_pow, mul_one]
  push_cast; ring

theorem radial_formula (G : SphereArea ν δ) (w : S) (hs : 0 < s)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f (logRadius (square δ w v)) ∂ν) =
      ∫⁻ t, ENNReal.ofReal (2*s*areaFactor (radius s t) 1) * f (-(s*t)) := by
  have hm : Measurable (square δ w) := (G.area w).meas.pow_const 2
  have he : Measurable (fun u ↦ f (logRadius u)) := hf.comp logRadius_meas
  rw [← lintegral_map he hm, uniform_square G w, ← latitude_range hs,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun t _ ↦ (latitude_prime s t).hasDerivWithinAt) (latitude_injective hs).injOn,
    Measure.restrict_univ]
  apply lintegral_congr; intro t
  rw [inverse_radius, abs_neg, abs_of_pos (mul_pos (by positivity)
    (areaFactor_pos (radius_pos s t) _))]

end Laughlin.Tracer.Six

