import Laughlin.Angular

/-!
# The exact spherical Jacobian at the transition

The first position is put at the stereographic origin. Select a position
of largest stereographic modulus r and rotate it to r. The remaining four
positions are r times coordinates in the unit disc. For r = exp(−Lt)
the (unnormalized) measure in t has a factor L times the Jacobian below.
-/

noncomputable section
open Real Finset Filter
open scoped Topology
namespace Laughlin.Tracer

variable {m : ℕ}

/-- Add the magnetic cutoff only off the diagonal. -/
def soften (d : Distances m) (ℓ : ℝ) : Distances m :=
  fun i j ↦ if i = j then 1 else d i j + ℓ

def Positive (d : Distances m) := ∀ i j, i ≠ j → 0 < d i j
def UnitDiag (d : Distances m) := ∀ i, d i i = 1

theorem weight_anti {d e : Distances m} (h : ∀ i j, 0 < d i j ∧ d i j ≤ e i j) :
    weight e ≤ weight d := by
  apply exp_le_exp.mpr
  have he := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ)
    (fun j _ ↦ log_le_log (h i j).1 (h i j).2))
  linarith only [he]

theorem weight_soft {d : Distances m} (hd : Positive d) (hu : UnitDiag d)
    {ℓ : ℝ} (hl : 0 ≤ ℓ) : weight (soften d ℓ) ≤ weight d := by
  apply weight_anti
  intro i j
  by_cases h : i = j
  · subst j; simp [hu i, soften]
  · exact ⟨hd i j h, by simp [soften, h, hl]⟩

def flat (m : ℕ) (u : ℝ) : Distances m := fun i j ↦ if i = j then 1 else u

def degree (m : ℕ) := (m:ℝ)*((m:ℝ)-1)/3

theorem flat_weight (m : ℕ) (u : ℝ) : weight (flat m u) = singular (degree m) u := by
  have h : ∀ i j : Fin m, log (flat m u i j) = log u - (if i = j then log u else 0) := by
    intro i j; by_cases hij : i = j <;> simp [flat, hij]
  unfold weight singular degree
  congr 1
  simp_rw [h, sum_sub_distrib]
  simp
  ring

theorem soft_ceiling {d : Distances m} (hd : ∀ i j, i ≠ j → 0 ≤ d i j)
    {ℓ : ℝ} (hl : 0 < ℓ) : weight (soften d ℓ) ≤ singular (degree m) ℓ := by
  rw [← flat_weight]
  apply weight_anti
  intro i j
  by_cases h : i = j
  · simp [h, flat, soften]
  · simp [h, flat, soften, hl, hd i j h]

theorem critical_degree : degree 6 = 10 := by norm_num [degree]

/-- Stereographic metric factors for the chosen list of radii u. -/
def metricFactor (r u : ℝ) := 1 + r^2*u^2

theorem metric_one (r u : ℝ) : 1 ≤ metricFactor r u :=
  le_add_of_nonneg_right (by positivity)

theorem metric_pos (r u : ℝ) : 0 < metricFactor r u :=
  zero_lt_one.trans_le (metric_one _ _)

def chord (r : ℝ) (u : Fin m → ℝ) (d : Distances m) : Distances m :=
  fun i j ↦ if i = j then 1 else
    r * d i j / (√(metricFactor r (u i)) * √(metricFactor r (u j)))

theorem chord_pos {r : ℝ} (hr : 0 < r) (u : Fin m → ℝ) {d : Distances m}
    (hd : Positive d) : Positive (chord r u d) := by
  intro i j hij
  rw [chord, if_neg hij]
  exact div_pos (mul_pos hr (hd i j hij))
    (mul_pos (sqrt_pos_of_pos (metric_pos _ _)) (sqrt_pos_of_pos (metric_pos _ _)))

theorem chord_diag (r : ℝ) (u : Fin m → ℝ) (d : Distances m) :
    UnitDiag (chord r u d) := by intro i; simp [chord]

def metricSum (r : ℝ) (u : Fin m → ℝ) := ∑ i, log (metricFactor r (u i))

theorem metricSum_nn (r : ℝ) (u : Fin m → ℝ) : 0 ≤ metricSum r u :=
  sum_nonneg fun _ _ ↦ log_nonneg (metric_one _ _)

/-- The diagonal is removed exactly once per row, including for the
metric correction. -/
theorem chord_log {r : ℝ} (hr : 0 < r) (u : Fin m → ℝ) {d : Distances m}
    (hd : Positive d) (hu : UnitDiag d) :
    (∑ i, ∑ j, log (chord r u d i j)) =
      (∑ i, ∑ j, log (d i j)) + m*((m:ℝ)-1)*log r - ((m:ℝ)-1)*metricSum r u := by
  let a := fun i ↦ log (metricFactor r (u i))
  have h : ∀ i j, log (chord r u d i j) =
      log (d i j) + log r - a i/2 - a j/2 -
      (if i = j then log r - a i else 0) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [chord, if_pos rfl, hu i, log_one, if_pos rfl]
      ring
    · have hi := metric_pos r (u i)
      have hj := metric_pos r (u j)
      have h₁ := (sqrt_pos_of_pos hi).ne'
      have h₂ := (sqrt_pos_of_pos hj).ne'
      rw [chord, if_neg hij, log_div (mul_pos hr (hd i j hij)).ne' (mul_ne_zero h₁ h₂),
        log_mul hr.ne' (hd i j hij).ne', log_mul h₁ h₂, log_sqrt hi.le, log_sqrt hj.le,
        if_neg hij]
      unfold a; ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib]
  simp [metricSum, a, ← mul_sum, ← sum_div, sum_sub_distrib]
  ring

def jac (r : ℝ) (u : Fin 6 → ℝ) := exp (10 * log r - 2 * metricSum r u)
def attenuation (r : ℝ) (u : Fin 6 → ℝ) := exp (-(metricSum r u)/3)

/-- The factor r^10 from the logarithmic radial coordinate cancels the
r^(-10) from the fifteen inverse two-thirds powers. -/
theorem critical_cancellation {r : ℝ} (hr : 0 < r) (u : Fin 6 → ℝ)
    {d : Distances 6} (hd : Positive d) (hu : UnitDiag d) :
    jac r u * weight (chord r u d) = weight d * attenuation r u := by
  unfold jac weight attenuation
  rw [← exp_add, ← exp_add, chord_log hr u hd hu]
  norm_num
  ring_nf

theorem attenuation_le (r : ℝ) (u : Fin 6 → ℝ) : attenuation r u ≤ 1 :=
  exp_le_one_iff.mpr (by linarith [metricSum_nn r u])

theorem attenuation_decay {r : ℝ} (hr : 0 < r) {u : Fin 6 → ℝ} (hu : u 0 = 1) :
    attenuation r u ≤ exp (-(2/3)*log r) := by
  have h : log (metricFactor r (u 0)) ≤ metricSum r u :=
    single_le_sum (f := fun i ↦ log (metricFactor r (u i)))
      (fun _ _ ↦ log_nonneg (metric_one _ _)) (mem_univ _)
  have h' : log (r^2) ≤ log (metricFactor r (u 0)) := by
    apply log_le_log (by positivity)
    simp [metricFactor, hu]
  rw [log_pow, Nat.cast_ofNat] at h'
  exact exp_le_exp.mpr (by linarith)

def radius (L t : ℝ) := exp (-(L*t))

theorem radius_pos (L t : ℝ) : 0 < radius L t := exp_pos _

theorem radius_zero {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ radius (L n) t) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (hL.atTop_mul_const ht)

theorem metric_limit {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun n ↦ metricFactor (r n) v) atTop (𝓝 1) := by
  simpa [metricFactor] using (tendsto_const_nhds (x := (1:ℝ))).add
    ((hr.pow 2).mul_const (v^2))

theorem attenuation_limit {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (u : Fin 6 → ℝ) :
    Tendsto (fun n ↦ attenuation (r n) u) atTop (𝓝 1) := by
  have h : Tendsto (fun n ↦ metricSum (r n) u) atTop (𝓝 0) := by
    simpa [metricSum] using tendsto_finset_sum univ
      (fun i _ ↦ (metric_limit hr (u i)).log one_ne_zero)
  simpa [attenuation] using Real.continuous_exp.continuousAt.tendsto.comp (h.neg.div_const 3)

/-- Every non-coincident scaled pair separates in magnetic units for 0<t<1. -/
theorem separation_limit {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (u : Fin m → ℝ) {d : Distances m}
    (hd : Positive d) (i j : Fin m) (hij : i ≠ j) :
    Tendsto (fun n ↦ exp (L n) * chord (radius (L n) t) u d i j) atTop atTop := by
  have hr := radius_zero hL ht
  have h₁ := (metric_limit hr (u i)).sqrt
  have h₂ := (metric_limit hr (u j)).sqrt
  have h₃ : Tendsto (fun n ↦ d i j / (√(metricFactor (radius (L n) t) (u i)) *
      √(metricFactor (radius (L n) t) (u j)))) atTop (𝓝 (d i j)) := by
    simpa using (tendsto_const_nhds (x := d i j)).div (h₁.mul h₂) (by simp)
  have h₄ := (Real.tendsto_exp_atTop.comp
    (hL.atTop_mul_const (by linarith : 0 < 1-t))).atTop_mul_pos (hd i j hij) h₃
  refine h₄.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, chord, if_neg hij, radius]
  rw [show L n * (1-t) = L n + -(L n*t) by ring, exp_add]
  ring

end Laughlin.Tracer
