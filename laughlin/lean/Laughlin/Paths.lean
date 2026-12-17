import Laughlin.Bounds

/-!
# From local response to oscillation

A term records the speed of one moving pin, 1 + its distance to the probes,
and its contribution to a derivative. Tests restrict to probes that are
remote on the scale in question. Stationary pins cost zero at any distance.

For an outward path of length L, use the parameter u = t/(1+t), where t is
arclength. Then dt/du = (1+t)^2. The loss of two powers is harmless. This
avoids a bound proportional to the total diameter of the sphere.
-/

noncomputable section
open Set
namespace Laughlin

/-- Collections of physical measurements. The interpretation by spectral
filters is in the response module and the assembly theorems. -/
structure Tests where
  response : ℝ → ℝ → ℝ → Prop
  correlation : ℝ → ℝ → Prop

structure Tests.Decay (T : Tests) (s : Scale) : Prop where
  moving : ∀ d v z, T.response d v z → |z| * d ^ 6 ≤ s.δ * v
  pair : ∀ d z, T.correlation d z → |z| * d ^ 4 ≤ s.δ

variable {s : Scale} {T : Tests} {m : ℕ}

/-- Rotation covariance writes the derivative as at most m local derivatives.
r is 1 plus a reference distance. The bounds here are purely kinematic. -/
def Driven (T : Tests) (s : Scale) (m : ℕ) (r z : ℝ) : Prop :=
  ∃ a : Fin m → ℝ, z = ∑ i, a i ∧ ∀ i, a i = 0 ∨
    ∃ d v, 1 ≤ d ∧ r ≤ s.B * d ∧ v ≤ s.B^2 * d^2 ∧ T.response d v (a i)

/-- One arc with normalized parameter in [0,1]. -/
def Arc (T : Tests) (s : Scale) (m : ℕ) (r x y : ℝ) : Prop :=
  ∃ f f' : ℝ → ℝ, f 0 = x ∧ f 1 = y ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t ∧ Driven T s m r (f' t)

def tail (r : ℝ) := 1 / r^4

theorem tail_nonneg (r : ℝ) : 0 ≤ tail r := by unfold tail; positivity

theorem tail_le {r : ℝ} (h : 1 ≤ r) : tail r ≤ 1 := by
  exact div_le_self zero_le_one (one_le_pow₀ h)

theorem Tests.Decay.correlation_bound (dec : T.Decay s) {d z : ℝ}
    (hd : 1 ≤ d) (ht : T.correlation d z) : |z| ≤ tail d * s.e 0 := by
  have hp : 0 < d^4 := pow_pos (by linarith) _
  rw [tail, s.base, div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]
  exact dec.pair d z ht

theorem Tests.Decay.one_pin (dec : T.Decay s) {r d v z : ℝ} (hr : 1 ≤ r)
    (hd : 1 ≤ d) (hrd : r ≤ s.B * d) (hv : v ≤ s.B^2 * d^2)
    (ht : T.response d v z) : |z| ≤ tail r * s.e 6 := by
  have hB := s.pos
  have hp : 0 < d := by linarith
  have hδ := s.nonneg
  rw [tail, Scale.e, div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos (by linarith : 0 < r) _)]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    |z| * r^4 * d^2 ≤ |z| * (s.B * d)^4 * d^2 := by gcongr
    _ = (|z| * d^6) * s.B^4 := by ring
    _ ≤ (s.δ * (s.B^2 * d^2)) * s.B^4 :=
      mul_le_mul_of_nonneg_right ((dec.moving _ _ _ ht).trans
        (mul_le_mul_of_nonneg_left hv hδ)) (by positivity)
    _ = _ := by ring

theorem Driven.bound (dec : T.Decay s) (hm : (m : ℝ) ≤ s.B)
    {r z : ℝ} (hr : 1 ≤ r) (h : Driven T s m r z) :
    |z| ≤ tail r * s.e 7 := by
  obtain ⟨a, rfl, ha⟩ := h
  have hb : ∀ i, |a i| ≤ tail r * s.e 6 := by
    intro i
    rcases ha i with hi | ⟨d, v, hd, hrd, hv, ht⟩
    · rw [hi, abs_zero]; exact mul_nonneg (tail_nonneg _) (s.nn _)
    · exact dec.one_pin hr hd hrd hv ht
  calc
    _ ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, tail r * s.e 6 := Finset.sum_le_sum fun i _ ↦ hb i
    _ = (m : ℝ) * (tail r * s.e 6) := by simp
    _ ≤ s.B * (tail r * s.e 6) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (tail_nonneg _) (s.nn _))
    _ = _ := by rw [s.succ 6]; ring

theorem Arc.bound (dec : T.Decay s) (hm : (m : ℝ) ≤ s.B)
    {r x y : ℝ} (hr : 1 ≤ r) (h : Arc T s m r x y) :
    |x-y| ≤ tail r * s.e 7 := by
  obtain ⟨f, f', rfl, rfl, hf⟩ := h
  have hp := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := f') (f := f) (s := Icc (0:ℝ) 1)
    (fun t ht ↦ (hf t ht).1.hasDerivWithinAt)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact Driven.bound dec hm hr (hf t ht).2)
    (convex_Icc _ _) (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa [Real.norm_eq_abs] using hp

theorem Arc.oscillation (dec : T.Decay s) (hm : (m : ℝ) ≤ s.B)
    {x y : ℝ} (h : Arc T s m 1 x y) : s.Err 7 (x-y) := by
  simpa [tail] using Arc.bound dec hm le_rfl h

theorem two_arcs (dec : T.Decay s) (hm : (m : ℝ) ≤ s.B)
    {x y r : ℝ} (hr : 1 ≤ r) (h : ∃ z, Arc T s m r x z ∧ Arc T s m r y z) :
    |x - y| ≤ tail r * s.e 8 := by
  obtain ⟨z, hx, hy⟩ := h
  calc
    _ ≤ |x-z| + |y-z| := by rw [abs_sub_comm y]; exact abs_sub_le _ _ _
    _ ≤ tail r * s.e 7 + tail r * s.e 7 := add_le_add (hx.bound dec hm hr) (hy.bound dec hm hr)
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (s.twice _) (tail_nonneg _)

end Laughlin
