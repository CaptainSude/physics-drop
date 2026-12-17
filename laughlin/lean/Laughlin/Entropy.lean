import Laughlin.Potential

/-!
# Reweighting from a separated list

The scalar inequality log t ≤ t−1 applied to the normalized likelihood
ratio transfers a lower bound from a separated state to any other list.
The reference density occurs only through its defining marginal identity.
-/
noncomputable section
open MeasureTheory Real Filter Finset
namespace Laughlin.Tracer.Plasma

variable {X : Type*} {m N : ℕ} {d : X → X → ℝ}

def score (d : X → X → ℝ) (A : Fin m → X) (x : Fin N → X) :=
  ∑ i, ∑ k, log (d (A i) (x k))

theorem kernel_log {A : Fin m → X} {x : Fin N → X} (ha : ∀ i k, 0 < d (A i) (x k))
    (hk : 0 < kernel d A x) :
    log (kernel d A x) = log (reservoir d x) + 2 * score d A x := by
  have hi (i) : 0 < insertion d (A i) x := prod_pos fun k _ ↦ pow_pos (ha i k) _
  have hp : 0 < ∏ i, insertion d (A i) x := prod_pos fun i _ ↦ hi i
  have hr := pos_of_mul_pos_left hk hp.le
  rw [kernel,log_mul hr.ne' hp.ne', log_prod _ _ (fun i _ ↦ (hi i).ne'),score,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [insertion,log_prod _ _ (fun j _ ↦ (pow_pos (ha i j) _).ne'), Finset.mul_sum]
  simp only [log_pow, Nat.cast_ofNat]

theorem likelihood {a b v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hw : 0 < w) :
    b * (log a - log b) - b * (log v - log w) ≤ (w/v)*a - b := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hw ha) (mul_pos hv hb))
  rw [log_div (mul_pos hw ha).ne' (mul_pos hv hb).ne', log_mul hw.ne' ha.ne',
    log_mul hv.ne' hb.ne'] at h
  have he : b * (w*a/(v*b)-1) = w/v*a-b := by field_simp
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Definition of the one-electron factorial density with respect to V=Nσ.
This is an identity of expectations for all integrable observables. -/
def Marginal (μ : Measure X) (d : X → X → ℝ) (B : Fin m → X) (N : ℕ) (ρ : X → ℝ) :=
  ∀ f : X → ℝ, Integrable f μ →
    (∫ x, kernel d B x * (∑ k, f (x k)) ∂configMeasure μ N) =
      Z μ d N B * ∫ x, ρ x * f x ∂volumeN μ N

variable (geo : SphereArea μ d)
include geo

theorem score_int_one (B : Fin m → X) (N : ℕ) (a : X) :
    Integrable (fun x ↦ kernel d B x * ∑ k, log (d a (x k))) (configMeasure μ N) := by
  apply Integrable.bdd_mul _ (kernel_int geo N B).aestronglyMeasurable
    ⟨1,fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nn _ _ _)]; exact kernel_le geo _ _⟩
  apply integrable_finset_sum
  intro k _
  exact (measurePreserving_eval (fun _ : Fin N ↦ μ) k).integrable_comp_of_integrable (log_int geo a)

theorem score_int (B A : Fin m → X) (N : ℕ) :
    Integrable (fun x ↦ kernel d B x * score d A x) (configMeasure μ N) := by
  simp only [score,Finset.mul_sum]
  have hi := integrable_finset_sum univ (fun i _ ↦ score_int_one geo B N (A i))
  simpa only [Finset.mul_sum] using hi

theorem relative_entropy (B A : Fin m → X) (N : ℕ) :
    2 * ((∫ x, kernel d B x * score d A x ∂configMeasure μ N) -
        (∫ x, kernel d B x * score d B x ∂configMeasure μ N)) ≤
      Z μ d N B * (log (Z μ d N A) - log (Z μ d N B)) := by
  let g := fun x : Fin N → X ↦ kernel d B x * score d A x
  let f := fun x : Fin N → X ↦ kernel d B x * score d B x
  let k := kernel d B (N := N)
  let j := kernel d A (N := N)
  let v := Z μ d N A
  let w := Z μ d N B
  have hv : 0 < v := Z_pos geo _ _
  have hw : 0 < w := Z_pos geo _ _
  have hg : Integrable g (configMeasure μ N) := score_int geo _ _ _
  have hf : Integrable f (configMeasure μ N) := score_int geo _ _ _
  have hj : Integrable j (configMeasure μ N) := kernel_int geo _ _
  have hk : Integrable k (configMeasure μ N) := kernel_int geo _ _
  have h₁ : Integrable (fun x ↦ 2 * (g x - f x)) (configMeasure μ N) := (hg.sub hf).const_mul 2
  have h₂ := hk.mul_const (log v - log w)
  have h₃ := hj.const_mul (w/v)
  have he : (fun x ↦ 2 * (g x - f x) - k x * (log v-log w)) ≤ᵐ[configMeasure μ N]
      (fun x ↦ w/v*j x - k x) := by
    filter_upwards [kernel_ae geo N A,kernel_ae geo N B,
      no_hole_collision geo N A,no_hole_collision geo N B] with x ha hb ha' hb'
    have h := likelihood ha hb hv hw
    rw [kernel_log ha' ha, kernel_log hb' hb] at h
    unfold g f k j
    linarith only [h]
  have h := integral_mono_ae (h₁.sub h₂) (h₃.sub hk) he
  simp only [Pi.sub_apply] at h
  rw [integral_sub h₁ h₂, integral_sub h₃ hk,integral_const_mul,integral_const_mul,
    integral_mul_const,integral_sub hg hf] at h
  change 2*((∫ x, g x ∂configMeasure μ N)-(∫ x, f x ∂configMeasure μ N)) -
    w*(log v-log w) ≤ w/v*v-w at h
  rw [div_mul_cancel₀ _ hv.ne',sub_self] at h
  exact sub_nonpos.mp h

variable {Θ : Type*} [MeasurableSpace Θ] {s : Scale} {T : Tests}
  {G : Surface (volumeN μ N) Θ s m} (P : Gas G T)
  {B : Fin m → X} (hm : Marginal μ d B N P.ρ)
include hm

theorem score_mean (A : Fin m → X) :
    (∫ x, kernel d B x * score d A x ∂configMeasure μ N) =
      Z μ d N B * ∑ i, potential P d (A i) := by
  unfold score
  have he (x : Fin N → X) : kernel d B x * (∑ i, ∑ k, log (d (A i) (x k))) =
      ∑ i, kernel d B x * (∑ k, log (d (A i) (x k))) := Finset.mul_sum _ _ _
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ ↦ score_int_one geo B N (A i)),Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ hm _ (log_int geo _)

theorem Jensen (A : Fin m → X) :
    2 * ∑ i, (potential P d (A i)-potential P d (B i)) ≤
      log (Z μ d N A) - log (Z μ d N B) := by
  have h := relative_entropy geo B A N
  rw [score_mean geo P hm A,score_mean geo P hm B,← mul_sub,mul_left_comm,
    ← sum_sub_distrib] at h
  exact le_of_mul_le_mul_left h (Z_pos geo _ _)

theorem compare_below {A : Fin m → X} {U ℓ M : ℝ}
    (h : Nearby d (U*ℓ) A B) (hu : 0 ≤ U)
    (hl : 0 < ℓ) (hl' : ℓ ≤ 1) (hN : N*ℓ^2 = 1)
    (hM : (∫ x, |P.dev x| ∂volumeN μ N) ≤ M) :
    log (Z μ d N B) ≤ log (Z μ d N A) + 4*m*U*(M+16) := by
  have ha := sum_le_sum (s := univ) fun i _ ↦
    (abs_le.mp (potential_bound geo P (h i) hu hl hl' hN hM)).1
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  linarith only [ha,Jensen geo P hm A]

end Laughlin.Tracer.Plasma

