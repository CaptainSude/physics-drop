import Laughlin.Convergence

/-!
# The two ends of the scale interval

In the chart the pole is a and the point of greatest stereographic
radius fixes direction b. The new variables are t = −log r/L and the
four free disc coordinates. We remove the constant Jacobian factor L.
-/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Laughlin.Tracer.Six

abbrev Disc (X : Type*) := Fin 4 → X
abbrev Chart (X : Type*) := ℝ × Disc X

variable {X : Type*} {d : X → X → ℝ} {a b : X}
  {L : ℕ → ℝ} {W : ℕ → Chart X → ℝ} {A : ℝ}

def radii (d : X → X → ℝ) (a : X) (x : Disc X) : Fin 6 → ℝ :=
  Fin.cons 1 (Fin.cons 0 (d a ∘ x))

def distances (d : X → X → ℝ) (a b : X) (p : Chart X) :=
  chord (exp p.1) (radii d a p.2) (anchored d a b p.2)

def point (L : ℝ) (p : Chart X) : Chart X := (-(L*p.1), p.2)

def density (d : X → X → ℝ) (a : X) (L : ℕ → ℝ) (W : ℕ → Chart X → ℝ)
    (n : ℕ) (p : Chart X) :=
  jac (radius (L n) p.1) (radii d a p.2) * W n (point (L n) p)

def window (d : X → X → ℝ) (a b : X) (z : ℝ) (p : Chart X) :=
  (Ioo 0 z).indicator (fun _ ↦ (1:ℝ)) p.1 * shape d a b p.2

def decay (t : ℝ) :=
  (Iic 0).indicator exp t + (Ioi 0).indicator (fun x ↦ exp 1 * exp (-x)) t

theorem decay_left {t : ℝ} (ht : t ≤ 0) : decay t = exp t := by
  simp [decay, ht, not_lt.mpr ht]

theorem decay_right {t : ℝ} (ht : 0 < t) : decay t = exp (1-t) := by
  simp [decay, ht, not_le.mpr ht, sub_eq_add_neg, exp_add]

theorem jac_pos (r) (u) : 0 < jac r u := exp_pos _

variable (H : Magnetic L (distances d a b) W A)
include H

theorem density_pos (n) (p : Chart X) : 0 < density d a L W n p :=
  mul_pos (jac_pos _ _) (H.positive _ _)

variable {p : Chart X} (hp : Positive (anchored d a b p.2))
include hp

theorem major (n) :
    density d a L W n p ≤ A * (shape d a b p.2 *
      attenuation (radius (L n) p.1) (radii d a p.2)) := by
  unfold density shape
  rw [← critical_cancellation (radius_pos _ _) _ hp (anchored_diag _ _ _ _),
    mul_left_comm A]
  exact mul_le_mul_of_nonneg_left
    (H.uncut n (y := point (L n) p) (chord_pos (radius_pos _ _) _ hp) (chord_diag _ _ _))
    (jac_pos _ _).le

theorem big_radius (n) : density d a L W n p ≤
    A * (shape d a b p.2 * exp (-(L n * (-(2/3)*p.1)))) := by
  have h := attenuation_decay (radius_pos (L n) p.1)
    (u := radii d a p.2) (by rfl)
  rw [radius, log_exp, show -(2/3)*-(L n*p.1) = -(L n * (-(2/3)*p.1)) by ring] at h
  exact (major H hp n).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (weight_pos _).le) (by linarith [H.constant]))

theorem small_radius (n) : density d a L W n p ≤
    A * exp (-(L n * (10*(p.1-1)))) := by
  have hd : Positive (distances d a b (point (L n) p)) :=
    chord_pos (radius_pos _ _) _ hp
  have h := H.ceiling n (y := point (L n) p) (fun i j hij ↦ (hd i j hij).le)
  refine (mul_le_mul_of_nonneg_left h
    (jac_pos (radius (L n) p.1) (radii d a p.2)).le).trans ?_
  rw [mul_left_comm, jac, critical_degree, singular, ← exp_add, radius, log_exp, log_exp]
  apply mul_le_mul_of_nonneg_left _ (by linarith [H.constant] : 0 ≤ A)
  exact exp_le_exp.mpr (by linarith only [metricSum_nn (exp (-(L n*p.1))) (radii d a p.2)])

theorem envelope (n) : ‖density d a L W n p‖ ≤
    A * (decay p.1 * (shape d a b p.2 + 1)) := by
  rw [Real.norm_eq_abs, abs_of_pos (density_pos H _ _)]
  have ha : 0 ≤ A := by linarith [H.constant]
  have hsh : 0 ≤ shape d a b p.2 := (weight_pos _).le
  have hl := H.start n
  rcases le_or_gt p.1 0 with ht | ht
  · rw [decay_left ht, mul_comm (exp p.1)]
    apply (big_radius H hp n).trans
    have he : -(L n * (-(2/3)*p.1)) ≤ p.1 := by nlinarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (exp_le_exp.mpr he)
      (exp_pos _).le (by linarith)) ha
  rw [decay_right ht]
  rcases le_or_gt p.1 1 with ht' | ht'
  · rw [mul_comm (exp _)]
    apply (major H hp n).trans
    have he := (attenuation_le (radius (L n) p.1) (radii d a p.2)).trans
      (one_le_exp_iff.mpr (sub_nonneg.mpr ht'))
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) he
      (exp_pos _).le (by linarith)) ha
  · apply (small_radius H hp n).trans
    have he : -(L n * (10*(p.1-1))) ≤ 1-p.1 := by nlinarith
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr he).trans
      (le_mul_of_one_le_right (exp_pos _).le (by linarith))) ha

theorem inside (ht : 0 < p.1) (ht' : p.1 < 1) :
    Tendsto (fun n ↦ density d a L W n p) atTop (𝓝 (shape d a b p.2)) := by
  have hr := radius_zero H.grows ht
  have hs : Separated L (distances d a b) (fun n ↦ point (L n) p) := by
    intro i j hij
    exact separation_limit H.grows ht ht' (radii d a p.2) hp i j hij
  have h := H.away _ hs
  have hl := (h.mul_const (shape d a b p.2)).mul (attenuation_limit hr (radii d a p.2))
  rw [one_mul, mul_one] at hl
  refine hl.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [mul_assoc, shape, ← critical_cancellation (radius_pos _ _) _ hp (anchored_diag _ _ _ _)]
  change W n (point (L n) p) / weight (distances d a b (point (L n) p)) *
    (jac (radius (L n) p.1) (radii d a p.2) *
      weight (distances d a b (point (L n) p))) = _
  rw [mul_left_comm, div_mul_cancel₀ _ (weight_pos _).ne']
  rfl

theorem outside (ht : p.1 < 0 ∨ 1 < p.1) :
    Tendsto (fun n ↦ density d a L W n p) atTop (𝓝 0) := by
  have hn := fun n ↦ (density_pos H n p).le
  rcases ht with ht | ht
  · apply squeeze_zero hn (big_radius H hp)
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      (H.grows.atTop_mul_const (show 0 < -(2/3)*p.1 by linarith))
    simpa using (h.const_mul (shape d a b p.2)).const_mul A
  · apply squeeze_zero hn (small_radius H hp)
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      (H.grows.atTop_mul_const (show 0 < 10*(p.1-1) by linarith))
    simpa using h.const_mul A

end Laughlin.Tracer.Six

