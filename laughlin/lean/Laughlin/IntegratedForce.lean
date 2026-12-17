import Laughlin.SeparatedInput

/-!
# From filtered locality to the normalization off collisions

The only occurrence of the force error in the proof is the screening
theorem, where it follows from the measured response and the flux system.
-/
noncomputable section
open MeasureTheory Filter Real Finset
open scoped ENNReal
namespace Laughlin.Tracer.Plasma
attribute [local instance] Cell.measΘ Cell.normed Cell.inner Cell.finite Cell.finA Cell.finB
  Cell.zeroA Cell.zeroB Cell.prob

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} {m N : ℕ} {R ℓ r b : ℝ} {Q : DecayBudget R}
  {A ref : Fin m → X} (I : Input μ d N m ℓ b Q)

omit [IsProbabilityMeasure μ] in
include I in
theorem Input.electrons : N ≠ 0 := by
  intro h
  have he := I.magnetic
  simp [h] at he

namespace Input
include I

omit [IsProbabilityMeasure μ] in
theorem scale_pos : 0 < R*ℓ := mul_pos (zero_lt_one.trans_le Q.onset) I.length

theorem derivative_control (ref : Fin m → X) (hr : R*ℓ ≤ r) (hr' : r ≤ b) :
    Controls I.paths (discrepancy μ d N ref) r (Q.coeff * ℓ / r^2) := by
  intro A i γ v hg t hsep
  let B := Function.update A i (γ t)
  obtain ⟨Y,hY⟩ := I.cells r hr hr' B hsep
  obtain ⟨p,w,D,q,hq,hw,hp,h₀,hj⟩ := hY i γ v hg t (by simp [B])
  have hm : Measurable (q t) := by
    rw [funext hp]; exact measurable_const.mul p.meas
  have hn : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast I.electrons
  have hi' : Integrable p.k μ :=
    (integrable_smul_measure hn (ENNReal.natCast_ne_top N)).mp p.integrable
  have hi : Integrable (q t) μ := by rw [funext hp]; exact hi'.const_mul _
  have hr₀ := I.scale_pos.trans_le hr
  have hd := discrepancy_derivative I.geo hq ref A i t hm hi Y.density (hsep.positive hr₀)
  have hpair : (∑ j ∈ univ.erase i, q t (A j)) = w * ∑ j, p.c j := by
    rw [← add_sum_erase _ _ (mem_univ i),h₀,zero_add,mul_sum]
    apply sum_congr rfl; intro j h
    have hji := (mem_erase.mp h).1
    rw [hp,hj j hji]
    simp only [B,Function.update_of_ne hji]
  have hfield : (∫ x, Y.P.ρ x * q t x ∂volumeN μ N) = w * p.field Y.P := by
    simp_rw [hp,mul_left_comm (Y.P.ρ _) w]
    rw [integral_const_mul]; rfl
  rw [hfield,hpair, mul_div_assoc,← mul_add] at hd
  refine ⟨_,hd,?_⟩
  rw [abs_mul]
  have hl := I.length
  have hv := I.paths.velocity _ _ hg
  refine (mul_le_mul hw (((Y.screened.force p).bound).trans Y.bounds.residual)
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem separated (P : Scales d ref b R) (ha : Apart d (2*r) A)
    (hr : R*ℓ ≤ r) (hr' : r ≤ b) :
    |discrepancy μ d N ref A| ≤ 2 * stepCost m b Q.coeff * ℓ / r := by
  have h : Screened I.paths (discrepancy μ d N ref) b R ℓ Q.coeff :=
    fun _ he he' ↦ I.derivative_control ref he he'
  have ht := doubling I.geo I.rings P Q.coeff_nn I.length h ha hr hr'
  rwa [discrepancy_ref I.geo, sub_zero] at ht

theorem magnetic_distance (P : Scales d ref b R) {u : ℝ} (ha : Apart d (2*(u*ℓ)) A)
    (hu : R ≤ u) (hb : u*ℓ ≤ b) :
    |discrepancy μ d N ref A| ≤ 2 * stepCost m b Q.coeff / u := by
  have hl := I.length
  have h := I.separated P ha (mul_le_mul_of_nonneg_right hu hl.le) hb
  exact h.trans (le_of_eq (by field_simp))

end Input
end Laughlin.Tracer.Plasma

