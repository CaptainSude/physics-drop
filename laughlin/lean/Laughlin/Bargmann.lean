import Laughlin.PhysicalLift
import Mathlib.MeasureTheory.Integral.Gamma

/-! # The planar Bargmann measure and its radial moments -/
noncomputable section
namespace Laughlin.Rim
open Chart MeasureTheory Real Finset Filter
open scoped ComplexConjugate Topology ENNReal
variable {n m q i j : ℕ}

def weightPlane (z : ℂ) := Real.exp (-‖z‖^2)/π

def plane : Measure ℂ :=
  MeasureTheory.volume.withDensity (fun z ↦ ENNReal.ofReal (weightPlane z))

theorem plane_meas : Measurable fun z ↦ ENNReal.ofReal (weightPlane z) := by
  unfold weightPlane; fun_prop

theorem plane_moment (i : ℕ) : (∫ z, ‖z‖^(2*i) ∂plane) = flat i := by
  have he := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ↑(2*i:ℕ))
    (by norm_num) (by have : 0 ≤ (↑(2*i:ℕ):ℝ) := Nat.cast_nonneg _; linarith)
  rw [show (↑(2*i:ℕ)+2:ℝ)/2 = (i:ℝ)+1 by push_cast; ring,Real.Gamma_nat_eq_factorial] at he
  have hu (z : ℂ) : 0 ≤ weightPlane z := div_nonneg (exp_pos _).le pi_pos.le
  have h (z : ℂ) :
      (ENNReal.ofReal (weightPlane z)).toReal • (‖z‖^(2*i)) =
      (‖z‖ ^ (↑(2*i:ℕ):ℝ) * exp (-‖z‖^(2:ℝ))) / π := by
    rw [ENNReal.toReal_ofReal (hu _),smul_eq_mul,weightPlane,Real.rpow_natCast,Real.rpow_two]
    ring
  rw [plane,integral_withDensity_eq_integral_toReal_smul plane_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [h]
  rw [integral_div,he,flat]
  field_simp

instance plane_probability : IsProbabilityMeasure plane := by
  have h := plane_moment 0
  simp only [mul_zero,pow_zero,flat,Nat.factorial_zero,Nat.cast_one,integral_const,smul_eq_mul,
    mul_one,Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem plane_finite (i : ℕ) : Integrable (fun z : ℂ ↦ ‖z‖^(2*i)) plane := by
  by_contra h
  exact (show 0 < flat i from Nat.cast_pos.mpr i.factorial_pos).ne
    ((integral_undef h).symm.trans (plane_moment i))

theorem plane_radial : Radial plane := by
  intro t ht
  have h : t ≠ 0 := norm_pos_iff.mp (by rw [ht]; norm_num)
  let R : ℂ ≃ₗᵢ[ℝ] ℂ := {
    toFun z := t*z
    invFun z := t⁻¹*z
    left_inv z := inv_mul_cancel_left₀ h z
    right_inv z := mul_inv_cancel_left₀ h z
    map_add' _ _ := mul_add ..
    map_smul' r z := by simp [Complex.real_smul]; ring
    norm_map' z := by change ‖t*z‖ = _; rw [norm_mul,ht,one_mul] }
  refine (Sphere.preserves_of_lintegral (g := R) R.continuous.measurable ?_).map_eq
  intro f hf
  rw [plane,lintegral_withDensity_eq_lintegral_mul _ plane_meas (g := fun y ↦ f (R y)) (hf.comp R.continuous.measurable),
    lintegral_withDensity_eq_lintegral_mul _ plane_meas hf]
  have he := lintegral_map (μ := MeasureTheory.volume) (plane_meas.mul hf) R.continuous.measurable
  rw [R.measurePreserving.map_eq] at he
  simpa only [Pi.mul_apply,Function.comp_apply,weightPlane,R.norm_map] using he.symm

end Laughlin.Rim
