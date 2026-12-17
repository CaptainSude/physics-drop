import Laughlin.SpinIntegrals

/-! # The radial part of the common-flux orbital measure -/
noncomputable section
namespace Laughlin.Rim
open MeasureTheory Sphere Real Finset
open scoped ENNReal ComplexConjugate
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} (R : Angle ν)
  {n m q k j : ℕ}

def weightAt (q : ℕ) (t : ℝ) := ENNReal.ofReal (((q:ℝ)+1)*(1-t)^q)

def latitude (q : ℕ) := ((MeasureTheory.volume : Measure ℝ).restrict
  (Set.Ioo 0 1)).withDensity (weightAt q)

def radiusAt (t : ℝ) := √(t/(1-t))

theorem moment_density (hj : j ≤ q) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (weightAt q t).toReal * radiusAt t ^ (2*j) =
      (q+1:ℝ) * (t^j*(1-t)^(q-j)) := by
  have hp := sub_pos.mpr ht.2
  have ht' := ht.1
  rw [weightAt,ENNReal.toReal_ofReal (by positivity),radiusAt,pow_mul,sq_sqrt (by positivity),
    div_pow,pow_sub₀ _ hp.ne' hj]
  ring

theorem latitude_moment (hj : j ≤ q) :
    (∫ t, radiusAt t ^ (2*j) ∂latitude q) = sphere q j := by
  rw [latitude,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (weightAt q) by unfold weightAt; fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
    (fun _ ht ↦ moment_density hj ht))) ?_
  rw [integral_const_mul,Split.beta_weight hj,mul_inv_cancel_left₀ (by positivity : (q:ℝ)+1 ≠ 0)]

instance latitude_probability : IsProbabilityMeasure (latitude q) := by
  have h := latitude_moment (Nat.zero_le q)
  simp only [mul_zero,pow_zero,sphere,Nat.choose_zero_right,Nat.cast_one,integral_const,
    smul_eq_mul,mul_one,Measure.real,inv_one] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

end Laughlin.Rim
