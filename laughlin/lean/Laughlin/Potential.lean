import Laughlin.BarePotential
import Laughlin.Plasma

/-! # Change in the logarithmic potential of a pinned gas

The constant part of the density cancels exactly. The off-cap integral
of the deviation is controlled by screening. A pair of small caps deals
with the two moving logarithmic singularities.
-/
noncomputable section
namespace Laughlin.Tracer.Plasma
open MeasureTheory Real Finset Filter
open scoped ENNReal

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ V : Measure X} {d : X → X → ℝ} {s : Scale} {T : Tests} {N m : ℕ}

def volumeN (μ : Measure X) (N : ℕ) := (N : ℝ≥0∞) • μ
 
instance (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) : IsFiniteMeasure (volumeN μ N) :=
  μ.smul_finite (ENNReal.natCast_ne_top N)

theorem deviation [IsFiniteMeasure V] {G : Surface V Θ s m} (P : Gas G T)
    (dec : T.Decay s) (small : s.e 9 ≤ 1/16)
    {R : ℝ} (area : ∑ i, V.real (G.cap i) ≤ R) :
    (∫ x, |P.dev x| ∂V) ≤ 8*R+1 := by
  have he : s.Err 9 (∫ x in exterior G.cap, |P.dev x| ∂V) :=
    Scale.Err.setIntegral G.exterior_meas G.tail_int.integrableOn G.tailArea
      (fun x hx ↦ by rw [abs_abs]; exact P.exterior_osc dec hx)
  have hd (i) : (∫ x in G.cap i, |P.dev x| ∂V) ≤ V.real (G.cap i)*8 := by
    simpa only [setIntegral_const, smul_eq_mul] using integral_mono
      P.dev_int.abs.integrableOn (integrable_const (μ := V.restrict (G.cap i)) (8:ℝ)) P.dev_bound
  rw [cap_partition _ G.cap_meas G.apart P.dev_int.abs]
  apply add_le_add
  · apply (Finset.sum_le_sum (fun i _ ↦ hd i)).trans
    rw [← sum_mul,mul_comm]
    gcongr
  exact (le_abs_self _).trans (he.bound.trans (small.trans (by norm_num)))

def potential {G : Surface V Θ s m} (P : Gas G T) (d : X → X → ℝ) (a : X) :=
  ∫ x, P.ρ x * log (d a x) ∂V

variable {a b x : X} {U ℓ : ℝ}
variable (geo : SphereArea μ d)
include geo

theorem log_step (hd : d a b ≤ U*ℓ) (hu : 0 ≤ U) (hl : 0 < ℓ)
    (ha : 0 < d a x) (hb : 0 < d b x) :
    log (d a x) - log (d b x) ≤ U*(1+invCap d b ℓ x) := by
  rw [← log_div ha.ne' hb.ne']
  apply (log_le_sub_one_of_pos (div_pos ha hb)).trans
  have h' : d a x / d b x - 1 ≤ U * (ℓ / d b x) := by
    rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ hb, add_mul,div_mul_cancel₀ _ hb.ne',one_mul]
    exact (geo.triangle a b x).trans (by gcongr)
  apply h'.trans
  apply mul_le_mul_of_nonneg_left _ hu
  by_cases h : d b x < ℓ
  · rw [invCap_inside geo hb h]
    exact le_add_of_nonneg_left zero_le_one
  exact (div_le_one_of_le₀ (le_of_not_gt h) hb.le).trans
    (le_add_of_nonneg_right (invCap_nn b hl x))

variable [IsProbabilityMeasure μ] {G : Surface (volumeN μ N) Θ s m}
  (P : Gas G T)

theorem potential_diff (a b : X) :
    potential P d a - potential P d b =
    ∫ x, P.dev x * (log (d a x) - log (d b x)) ∂volumeN μ N := by
  have hi (y) : Integrable (fun x ↦ log (d y x)) (volumeN μ N) := (log_int geo y).smul_measure (ENNReal.natCast_ne_top N)
  have he : ∫ x, log (d a x) - log (d b x) ∂volumeN μ N = 0 := by
    rw [integral_sub (hi a) (hi b),volumeN,integral_smul_measure,integral_smul_measure,
      log_mean geo a,log_mean geo b,sub_self]
  have hr (y) := weighted_integrable (hi y) P.meas ⟨4,P.pauli⟩
  unfold potential
  rw [← integral_sub (hr _) (hr _)]
  simp_rw [Gas.dev, sub_mul (P.ρ _) P.b, mul_sub (P.ρ _)]
  have hs := integral_sub ((hr a).sub (hr b)) (((hi a).sub (hi b)).const_mul P.b)
  simp only [Pi.sub_apply,integral_const_mul] at hs
  rw [he,mul_zero,sub_zero] at hs
  exact hs.symm

theorem potential_bound {M : ℝ} (hd : d a b ≤ U*ℓ) (hu : 0 ≤ U)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 1) (hN : N*ℓ^2 = 1)
    (hM : (∫ x, |P.dev x| ∂volumeN μ N) ≤ M) :
    |potential P d a - potential P d b| ≤ 2*U*(M+16) := by
  rw [potential_diff geo]
  let F := fun x ↦ U * (2*|P.dev x| + 8 * (invCap d a ℓ x + invCap d b ℓ x))
  have hi (y) : Integrable (invCap d y ℓ) (volumeN μ N) := (invCap_int geo y ℓ).smul_measure (ENNReal.natCast_ne_top N)
  have hdv := P.dev_int.abs.const_mul 2
  have hc : Integrable (fun x ↦ 8 * (invCap d a ℓ x + invCap d b ℓ x)) (volumeN μ N) := ((hi a).add (hi b)).const_mul 8
  have hf : Integrable F (volumeN μ N) := (hdv.add hc).const_mul U
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le hf ?_)
  · unfold F
    rw [integral_const_mul,integral_add hdv hc,integral_const_mul,integral_const_mul,
      integral_add (hi _) (hi _)]
    have hj (y) : ∫ x, invCap d y ℓ x ∂volumeN μ N = 2 := by
      rw [volumeN,integral_smul_measure,invCap_integral geo y hl hl',ENNReal.toReal_natCast,
        smul_eq_mul,mul_left_comm,hN,mul_one]
    rw [hj,hj]
    nlinarith only [mul_le_mul_of_nonneg_left hM hu]
  apply Measure.ae_smul_measure
  filter_upwards [(geo.area a).ae_pos,(geo.area b).ae_pos] with x ha hb
  rw [Real.norm_eq_abs,abs_mul]
  have h₁ := log_step geo hd hu hl ha hb
  have h₂ := log_step geo ((geo.symm b a).trans_le hd) hu hl hb ha
  have hn := invCap_nn (d := d) a hl x
  have hn' := invCap_nn (d := d) b hl x
  have h : |log (d a x) - log (d b x)| ≤ U * (2 + (invCap d a ℓ x + invCap d b ℓ x)) := by
    rw [abs_le]
    constructor <;> nlinarith
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
  unfold F
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hu
  rw [mul_add,mul_comm _ (2:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (P.dev_bound x) (add_nonneg hn hn'))

end Laughlin.Tracer.Plasma
